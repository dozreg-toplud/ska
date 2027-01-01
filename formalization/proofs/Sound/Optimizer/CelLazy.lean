import proofs.Total.CoerceMid
import proofs.Sound.Optimizer.CelPes
import proofs.Sound.Optimizer.CelWalk

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# (CEL) behind `+coerce-lazy`: `CelLazy` is a theorem

`CelLazy` (`proofs/Sound/Optimizer/CelMemberFold.lean`): behind `+coerce-lazy` of a member, the view through `unproxy` has the
local form of the cell guard at the entry block.  `+coerce-lazy` puts ops in FRONT of blocks and files requests;
`+collapse-shape` only allocates registers.  So a body behind is `front ++ body of the walk`:

* the body of the walk has the in-body guard by the walk field `cel` of `PreOptN` (`PreOptN.cel`, the text of
  `CelBodyW`);
* the front is made of ops with no `%hed` / `%tal` (`+lax-open`, `+sure-require-look`, the moves and fills of
  `sure-loop`) and of the ops of `+kern-need`, whose every `%hed` / `%tal` of a register `d` is behind `%mov r d`,
  `%cel d` of the same call.  The only thing that could break the guard of a `%tal d` is a write of `d` by the ops
  of the head part between; the destinations of a front are distinct (`CoCtx.dOne`) and no proxy
  (`CoCtx.newFix`), so there is none.

Parts: `NoSplit` and the emitters with no `%hed` / `%tal`; `CondS u ops` (the checker `SplitsIn` passes from every set
once the destinations are distinct and fixed by `u`) with `kernNeed_sp`; the state invariant `FrontC u g0 g` (every
block is a block of `g0` with a `CondS` front) kept by `sure-loop`, `+coerce-sure`, the walk over the entries and
`+coerce-lazy` (the skeletons are `sureLoopS_sh`, `coerceLazyS_sh`, `proofs/Total/CoEmit.lean`); the end
`celBody_of_ctx` over `CoCtx`, and

* **`celLazy : QRetO.CelLazy`** (through `coCtx_of_softPre`, `proofs/Total/CoerceMid.lean`, and the theorem
  `RunSpec.softPre`);
* **`celMember : WalkPreN → QRetO.CelMember`**: (CEL-N) of the top is a theorem from the walk's premise alone.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization
namespace SkaModel
namespace Opt

open Nock Formalization.SkaModel.Comp Formalization.SkaModel.Total
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.RunSpec
open Formalization.SkaModel.Glue Formalization.SkaModel.Path Formalization.Compiler Formalization.Hoon
open Lazy

/-! ## Ops that take no register apart -/

/-- No op of the list is a `%hed` or a `%tal`. -/
def NoSplit (ops : List Pole) : Prop := ∀ p ∈ ops, Glue.splitReg p = Option.none

theorem noSplit_nil : NoSplit [] := fun _ h => (nomatch h)

theorem noSplit_append {a b : List Pole} (ha : NoSplit a) (hb : NoSplit b) : NoSplit (a ++ b) :=
  fun p hp => (List.mem_append.1 hp).elim (ha p) (hb p)

theorem noSplit_laxWhole (w g r : Nat) (h t : Need) : NoSplit (laxWholeOps w g r h t) := by
  intro p hp
  unfold laxWholeOps at hp
  rcases List.mem_cons.1 hp with rfl | hp
  · rfl
  rcases List.mem_cons.1 hp with rfl | hp
  · rfl
  obtain ⟨x, -, rfl⟩ := List.mem_map.1 hp
  rfl

/-- An op that reads nothing takes no register apart. -/
theorem splitReg_of_noreads {p : Pole} (h : aliasReads p = []) : Glue.splitReg p = Option.none := by
  cases p with
  | hed s d =>
    exfalso
    have hs : s ∈ aliasReads (Pole.hed s d) := by
      simp only [aliasReads, aliasDst, poleRegs]
      by_cases e : s = d
      · subst e; simp
      · have : ([s, d] : List Nat).erase d = [s] := by simp [e]
        rw [this]; simp
    rw [h] at hs; cases hs
  | tal s d =>
    exfalso
    have hs : s ∈ aliasReads (Pole.tal s d) := by
      simp only [aliasReads, aliasDst, poleRegs]
      by_cases e : s = d
      · subst e; simp
      · have : ([s, d] : List Nat).erase d = [s] := by simp [e]
        rw [this]; simp
    rw [h] at hs; cases hs
  | _ => rfl

/-- The loop of `+sure-require-look` puts no `%hed` / `%tal` in front. -/
theorem lookPath_nosplit : ∀ (axe : Nat), 1 ≤ axe → ∀ (n : Need) (lop : List Pole) (g g' : Comp.Gen TM) (n' : Need)
    (lop' : List Pole), lookPath n axe lop g = some ((n', lop'), g') → Opt.NoSplit lop → Opt.NoSplit lop' := by
  apply lookPath_ind
  case lax => exact fun _ _ _ _ _ _ _ _ _ _ _ ih h => ih (Opt.noSplit_append (Opt.noSplit_laxWhole _ _ _ _ _) h)
  all_goals intros; solve_by_elim

theorem lookFold_nosplit : ∀ (l : List Nat) (n : Need) (lop : List Pole) (g g' : Comp.Gen TM) (n' : Need)
    (lop' : List Pole), lookFold l (n, lop) g = some ((n', lop'), g') → NoSplit lop → NoSplit lop'
  | [], n, lop, g, g', n', lop', h, hl0 => by cases h; exact hl0
  | a :: l, n, lop, g, g', n', lop', h, hl0 => by
    simp only [lookFold] at h
    obtain ⟨⟨n1, lop1⟩, g1, hs, h⟩ := bindC_some h
    refine lookFold_nosplit l n1 lop1 g1 g' n' lop' h ?_
    unfold RunSpec.lookStep at hs
    by_cases ha1 : a = 1
    · subst ha1
      simp only [ite_true, pure, StateT.pure, Option.some.injEq, Prod.mk.injEq] at hs
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hs
      exact hl0
    · by_cases ha0 : a = 0
      · simp [ha0] at hs
      · simp only [ha1, ha0, ite_false] at hs
        exact lookPath_nosplit a (by omega) n lop g g1 n1 lop1 hs hl0

/-- **`+sure-require-look` returns no `%hed` / `%tal`.** -/
theorem sureRequireLook_nosplit (sur : Sure LS) (g g' : Comp.Gen TM) (ned' : Need) (lop : List Pole)
    (h : sureRequireLook sur g = some ((ned', lop), g')) : NoSplit lop := by
  rw [sureRequireLook_eq] at h
  exact lookFold_nosplit _ _ _ _ _ _ _ h noSplit_nil

/-- **`+lax-open` returns no `%hed` / `%tal`.** -/
theorem laxOpen_nosplit (ned tgt : Need) (lok : List Nat) : NoSplit (laxOpen ned tgt lok).2 :=
  fun p hp => splitReg_of_noreads ((laxOpen_sh ned tgt lok).1 p hp)

/-! ## `+kern-need` -/

/-- **The guard of a front of ops, once its destinations are distinct and `u` fixes them**: seen through `u` it
passes the checker of the cell guard from every set. -/
def CondS (u : Nat → Nat) (ops : List Pole) : Prop :=
  (dsts ops).Nodup → (∀ x ∈ dsts ops, u x = x) → ∀ C, SplitsIn C (ops.map (renPole u))

theorem condS_nosplit (u : Nat → Nat) {ops : List Pole} (h : NoSplit ops) : CondS u ops :=
  fun _ _ C => splitsIn_nosplit (fun p hp => by
    obtain ⟨p0, hp0, rfl⟩ := List.mem_map.1 hp
    rw [splitReg_ren, h p0 hp0]; rfl)

theorem condS_nil (u : Nat → Nat) : CondS u [] := condS_nosplit u noSplit_nil

theorem condS_append {u : Nat → Nat} {a b : List Pole} (ha : CondS u a) (hb : CondS u b) : CondS u (a ++ b) := by
  intro nd fx C
  rw [dsts_append] at nd fx
  rw [List.map_append]
  exact splitsIn_append.2 ⟨ha (List.nodup_append.1 nd).1 (fun x hx => fx x (List.mem_append_left _ hx)) C,
    hb (List.nodup_append.1 nd).2.1 (fun x hx => fx x (List.mem_append_right _ hx)) _⟩

/-- The ops of one `%both` of `+kern-need`: the `%mov`, the `%cel`, the head part behind a `%hed` (or nothing),
the tail part behind a `%tal` (or nothing). -/
theorem condS_both {u : Nat → Nat} {r d xh xt : Nat} {hd tl H T : List Pole}
    (hhd : hd = [] ∨ hd = [Pole.hed d xh]) (htl : tl = [] ∨ tl = [Pole.tal d xt])
    (cH : CondS u H) (cT : CondS u T) :
    CondS u (Pole.mov r d :: Pole.cel d :: (hd ++ H ++ (tl ++ T))) := by
  intro nd fx C
  rw [dsts_cons_some (d := d) rfl, dsts_cons_none rfl] at nd fx
  have hud : u d = d := fx d List.mem_cons_self
  have hdn : d ∉ dsts (hd ++ H ++ (tl ++ T)) := (List.nodup_cons.1 nd).1
  have nd' := (List.nodup_cons.1 nd).2
  have fx' : ∀ x ∈ dsts (hd ++ H ++ (tl ++ T)), u x = x := fun x hx => fx x (List.mem_cons_of_mem _ hx)
  rw [dsts_append, dsts_append, dsts_append] at nd' fx' hdn
  -- no op of the head part writes `d`, seen through `u`
  have nowr : ∀ q ∈ (hd ++ H).map (renPole u), aliasDst q ≠ Option.some d := by
    intro q hq e
    obtain ⟨q0, hq0, rfl⟩ := List.mem_map.1 hq
    rw [Opt.aliasDst_ren] at e
    obtain ⟨x, hx, hxd⟩ := Option.map_eq_some_iff.1 e
    have hxm : x ∈ dsts (hd ++ H) := List.mem_filterMap.2 ⟨q0, hq0, hx⟩
    rw [dsts_append] at hxm
    have hxx : u x = x := fx' x (List.mem_append_left _ hxm)
    rw [hxx] at hxd
    subst hxd
    exact hdn (List.mem_append_left _ hxm)
  show SplitsIn C (Pole.mov (u r) (u d) :: Pole.cel (u d) :: ((hd ++ H ++ (tl ++ T)).map (renPole u)))
  rw [hud]
  refine ⟨fun s hs => (by cases hs), fun s hs => (by cases hs), ?_⟩
  have c2 : celStep (celStep C (Pole.mov (u r) d)) (Pole.cel d) d := Or.inl rfl
  rw [List.map_append, List.map_append, List.map_append]
  refine splitsIn_append.2 ⟨splitsIn_append.2 ⟨?_, ?_⟩, splitsIn_append.2 ⟨?_, ?_⟩⟩
  · rcases hhd with rfl | rfl
    · trivial
    · have hxh : u xh = xh := fx' xh (List.mem_append_left _ (List.mem_append_left _ (by
        rw [dsts_cons_some (d := xh) rfl]; exact List.mem_cons_self)))
      show SplitsIn _ [Pole.hed (u d) (u xh)]
      rw [hud]
      exact ⟨fun s hs => (by cases hs; exact c2), trivial⟩
  · exact cH (List.nodup_append.1 (List.nodup_append.1 nd').1).2.1
      (fun x hx => fx' x (List.mem_append_left _ (List.mem_append_right _ hx))) _
  · rcases htl with rfl | rfl
    · trivial
    · show SplitsIn _ [Pole.tal (u d) (u xt)]
      rw [hud]
      refine ⟨fun s hs => ?_, trivial⟩
      cases hs
      rw [← List.map_append]
      exact celAfter_keep c2 nowr
  · exact cT (List.nodup_append.1 (List.nodup_append.1 nd').2.1).2.1
      (fun x hx => fx' x (List.mem_append_right _ (List.mem_append_right _ hx))) _

theorem noSplit_laxParts (g r : Nat) : NoSplit (laxPartsOps g r) := by
  intro p hp
  simp only [laxPartsOps, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> rfl

theorem noSplit_mov (r d : Nat) : NoSplit [Pole.mov r d] := by
  intro p hp
  rcases List.mem_singleton.1 hp with rfl
  rfl

/-- **What `+kern-need` puts in front of its accumulator**, as a statement of a loop `k`. -/
def KSp (u : Nat → Nat) (k : Nat → List Pole → CM TM (List Pole)) : Prop :=
  ∀ r acc g g' ops, k r acc g = some (ops, g') → ∃ new, ops = new ++ acc ∧ CondS u new

theorem kernBoth_sp {u : Nat → Nat} {kh kt : Nat → List Pole → CM TM (List Pole)} (hh : KSp u kh)
    (ht : KSp u kt) (d : Nat) : KSp u (fun r acc => kernBoth r d kh kt acc) := by
  intro r acc g g' ops h
  unfold kernBoth at h
  obtain ⟨xt, g1, e1, h⟩ := bindC_some h
  cases e1
  obtain ⟨ops1, g2, e2, h⟩ := bindC_some h
  obtain ⟨T, rfl, cT⟩ := ht g.re acc _ g2 ops1 e2
  obtain ⟨xh, g3, e3, h⟩ := bindC_some h
  cases e3
  obtain ⟨ops2, g4, e4, h⟩ := bindC_some h
  obtain ⟨H, rfl, cH⟩ := hh g2.re _ _ g4 ops2 e4
  by_cases hrd : r = d
  · simp [hrd, crashM] at h
  · simp only [hrd, ite_false, pure, StateT.pure, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    by_cases hT : T = []
    · subst hT
      by_cases hH : H = []
      · subst hH
        exact ⟨Pole.mov r d :: Pole.cel d :: (([] : List Pole) ++ [] ++ ([] ++ [])), by simp,
          condS_both (xh := 0) (xt := 0) (Or.inl rfl) (Or.inl rfl) (condS_nil u) (condS_nil u)⟩
      · exact ⟨Pole.mov r d :: Pole.cel d :: ([Pole.hed d g2.re] ++ H ++ (([] : List Pole) ++ [])), by simp [hH],
          condS_both (xt := 0) (Or.inr rfl) (Or.inl rfl) cH (condS_nil u)⟩
    · by_cases hH : H = []
      · subst hH
        exact ⟨Pole.mov r d :: Pole.cel d :: (([] : List Pole) ++ [] ++ ([Pole.tal d g.re] ++ T)), by simp [hT],
          condS_both (xh := 0) (Or.inl rfl) (Or.inr rfl) (condS_nil u) cT⟩
      · exact ⟨Pole.mov r d :: Pole.cel d :: ([Pole.hed d g2.re] ++ H ++ ([Pole.tal d g.re] ++ T)),
          by simp [hT, hH], condS_both (Or.inr rfl) (Or.inr rfl) cH cT⟩

/-- **The loop of `+kern-need`**: what it puts in front passes the checker. -/
theorem kernLoop_sp (u : Nat → Nat) : ∀ (ned : Need), KSp u (fun r acc => kernLoop r ned acc)
  | Need.none => by
    intro r acc g g' ops h
    simp only [kernLoop, pure, StateT.pure, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨[], rfl, condS_nil u⟩
  | Need.this d => by
    intro r acc g g' ops h
    simp only [kernLoop] at h
    by_cases hrd : r = d
    · simp [hrd, crashM] at h
    · simp only [hrd, ite_false, pure, StateT.pure, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨[Pole.mov r d], rfl, condS_nosplit u (noSplit_mov r d)⟩
  | Need.pair p q => by
    intro r acc g g' ops h
    simp only [kernLoop] at h
    obtain ⟨rn, g1, e1, h⟩ := bindC_some h
    cases e1
    exact kernBoth_sp (kernLoop_sp u p) (kernLoop_sp u q) g.re r acc _ g' ops h
  | Need.both d hh t => by
    intro r acc g g' ops h
    simp only [kernLoop] at h
    exact kernBoth_sp (kernLoop_sp u hh) (kernLoop_sp u t) d r acc g g' ops h
  | Need.lax gg d hh t => by
    intro r acc g g' ops h
    simp only [kernLoop] at h
    by_cases hrd : r = d
    · simp [hrd, crashM] at h
    · simp only [hrd, ite_false, pure, StateT.pure, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨laxWholeOps r gg d hh t, rfl, condS_nosplit u (noSplit_laxWhole r gg d hh t)⟩

/-- **`+kern-need`**: its ops, seen through a map that fixes their destinations, pass the checker of the cell guard
from every set once the destinations are distinct. -/
theorem kernNeed_sp (u : Nat → Nat) {r : Nat} {ned : Need} {g g' : Comp.Gen TM} {ops : List Pole}
    (h : kernNeed r ned g = some (ops, g')) : CondS u ops := by
  obtain ⟨new, e, c⟩ := kernLoop_sp u ned r [] g g' ops h
  rw [List.append_nil] at e
  subst e
  exact c

/-! ## The fronts of `+coerce-lazy` -/

/-- **The state invariant**: every block is a block of `g0` with a front that passes the checker (`CondS`). -/
def FrontC (u : Nat → Nat) (g0 g : Comp.Gen TM) : Prop :=
  ∀ k b, HoonMap.get g.blocks k = some b →
    ∃ b0 K, HoonMap.get g0.blocks k = some b0 ∧ b = addB K b0 ∧ CondS u K

theorem frontC_refl (u : Nat → Nat) (g : Comp.Gen TM) : FrontC u g g :=
  fun k b hb => ⟨b, [], hb, rfl, condS_nil u⟩

theorem FrontC.same {u : Nat → Nat} {g0 g g' : Comp.Gen TM} (h : FrontC u g0 g) (e : g'.blocks = g.blocks) :
    FrontC u g0 g' := by
  intro k b hb
  rw [e] at hb
  exact h k b hb

/-- `+add-ops` of ops that pass the checker. -/
theorem FrontC.ops {u : Nat → Nat} {g0 g g' : Comp.Gen TM} {blk : Nat} {ops : List Pole} {un : Unit}
    (h : FrontC u g0 g) (hc : CondS u ops) (ha : addOps blk ops g = some (un, g')) : FrontC u g0 g' := by
  unfold addOps at ha
  by_cases hd : g.drop = true
  · rw [ite_eq_left hd] at ha
    cases ha
    exact h
  · rw [ite_eq_right hd] at ha
    obtain ⟨b, hb, e⟩ := Option.map_eq_some_iff.mp ha
    cases e
    intro k b' hb'
    have hb'' : HoonMap.get (HoonMap.put g.blocks blk { b with body := ops ++ b.body }) k = some b' := hb'
    rw [HoonMap.get_put] at hb''
    by_cases hk : k = blk
    · rw [ite_eq_left hk] at hb''
      cases hb''
      obtain ⟨b0, K, h0, rfl, cK⟩ := h blk b hb
      exact ⟨b0, ops ++ K, by rw [hk]; exact h0, by simp [addB, List.append_assoc], condS_append hc cK⟩
    · rw [ite_eq_right hk] at hb''
      exact h k b' hb''

theorem frontC_lift {u : Nat → Nat} {g0 : Comp.Gen TM} {blk : Nat} {ops : List Pole} {s s' : GenSf TM} {un : Unit}
    (hc : CondS u ops) (h : liftS (addOps blk ops) s = some (un, s')) (hF : FrontC u g0 s.g) :
    FrontC u g0 s'.g := by
  obtain ⟨g', hg, rfl⟩ := coLift h
  exact hF.ops hc hg

/-- `+kern-need` and `+add-ops`. -/
theorem frontC_kern {u : Nat → Nat} {g0 : Comp.Gen TM} {blk r : Nat} {nd : Need} {s s' : GenSf TM} {un : Unit}
    (h : liftS (do let ops ← kernNeed r nd; addOps blk ops : CM TM Unit) s = some (un, s'))
    (hF : FrontC u g0 s.g) : FrontC u g0 s'.g := by
  obtain ⟨g', hg, rfl⟩ := coLift h
  obtain ⟨ops, g1, e1, hg⟩ := bindC_some hg
  obtain ⟨eg1, -⟩ := kernNeed_sh e1
  have F1 : FrontC u g0 g1 := hF.same (by rw [eg1])
  exact F1.ops (kernNeed_sp u e1) hg

/-- `+soft-ask` moves no block. -/
theorem softAsk_g {o src x : Nat} {nd : Need} {s s' : GenSf TM} {un : Unit}
    (h : softAsk o src nd x s = some (un, s')) : s'.g = s.g := by
  unfold softAsk at h
  by_cases hd : s.g.drop = true
  · rw [ite_eq_left hd] at h
    cases h
    rfl
  · rw [ite_eq_right hd] at h
    obtain ⟨p, -, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨np, -, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨c, -, e⟩ := Option.map_eq_some_iff.mp h
    cases e
    rfl

theorem frontC_ask {u : Nat → Nat} {g0 : Comp.Gen TM} {o src x : Nat} {nd : Need} {s s' : GenSf TM} {un : Unit}
    (h : softAsk o src nd x s = some (un, s')) (hF : FrontC u g0 s.g) : FrontC u g0 s'.g :=
  hF.same (by rw [softAsk_g h])

theorem sureNoneS_front {u : Nat → Nat} {g0 : Comp.Gen TM} {o : Nat} {sof : Option SoftPart}
    {up : Option (Nat × Nat × Nat)} {tgt : Need} {s s' : GenSf TM} {un : Unit}
    (h : sureNoneS o sof up tgt s = some (un, s')) (hF : FrontC u g0 s.g) : FrontC u g0 s'.g := by
  unfold sureNoneS at h
  by_cases ht : tgt = Need.none
  · rw [ite_eq_left ht] at h
    cases h
    exact hF
  · rw [ite_eq_right ht] at h
    cases up with
    | none => cases h
    | some u0 =>
      obtain ⟨r, a, pos⟩ := u0
      dsimp only at h
      cases sof with
      | some p => exact frontC_ask h hF
      | none => exact frontC_kern h hF

/-- **The loop `sure-loop` of `+coerce-sure` keeps the fronts** (the skeleton of `sureLoopS_sh`). -/
theorem sureLoopS_front {u : Nat → Nat} {g0 : Comp.Gen TM} {o blk : Nat} {sof : Option SoftPart} :
    ∀ (nd : Need) (up : Option (Nat × Nat × Nat)) (x : Nat) (tgt : Need) (s s' : GenSf TM) (un : Unit),
      sureLoopS o blk sof up x nd tgt s = some (un, s') → FrontC u g0 s.g → FrontC u g0 s'.g := by
  intro nd
  induction nd with
  | none =>
    intro up x tgt s s' un h hF
    simp only [sureLoopS] at h
    exact sureNoneS_front h hF
  | lax g r hh t _ _ =>
    intro up x tgt s s' un h hF
    simp only [sureLoopS] at h
    cases h
  | this r =>
    intro up x tgt s s' un h hF
    simp only [sureLoopS] at h
    cases sof with
    | some p => exact frontC_ask h hF
    | none => exact frontC_kern h hF
  | pair p q ihp ihq =>
    intro up x tgt s s' un h hF
    cases tgt with
    | none =>
      simp only [sureLoopS] at h
      cases h
      exact hF
    | this d =>
      simp only [sureLoopS] at h
      exact sureNoneS_front h hF
    | both d th tt =>
      simp only [sureLoopS] at h
      exact sureNoneS_front h hF
    | pair tp tq =>
      simp only [sureLoopS] at h
      obtain ⟨u1, s1, e1, h⟩ := coBind h
      exact ihq _ _ _ _ _ _ h (ihp _ _ _ _ _ _ e1 hF)
    | lax g r th tt =>
      simp only [sureLoopS] at h
      obtain ⟨u0, s0, e0, h⟩ := coBind h
      have F0 := frontC_lift (condS_nosplit u (noSplit_laxParts g r)) e0 hF
      obtain ⟨u1, s1, e1, h⟩ := coBind h
      exact ihq _ _ _ _ _ _ h (ihp _ _ _ _ _ _ e1 F0)
  | both r hh t ihh iht =>
    intro up x tgt s s' un h hF
    cases tgt with
    | none =>
      simp only [sureLoopS] at h
      cases h
      exact hF
    | this d =>
      simp only [sureLoopS] at h
      by_cases hrd : r = d
      · rw [ite_eq_left hrd] at h
        cases h
      · rw [ite_eq_right hrd] at h
        exact frontC_lift (condS_nosplit u (noSplit_mov r d)) h hF
    | lax g d th tt =>
      simp only [sureLoopS] at h
      exact frontC_lift (condS_nosplit u (noSplit_laxWhole r g d th tt)) h hF
    | pair tp tq =>
      simp only [sureLoopS] at h
      by_cases hw : askWhole sof hh t tp tq = true
      · rw [ite_eq_left hw] at h
        exact frontC_ask h hF
      · rw [ite_eq_right hw] at h
        obtain ⟨u1, s1, e1, h⟩ := coBind h
        exact iht _ _ _ _ _ _ h (ihh _ _ _ _ _ _ e1 hF)
    | both d th tt =>
      simp only [sureLoopS] at h
      by_cases hrd : r = d
      · rw [ite_eq_left hrd] at h
        cases h
      · rw [ite_eq_right hrd] at h
        by_cases hw : askWhole sof hh t th tt = true
        · rw [ite_eq_left hw] at h
          exact frontC_ask h hF
        · rw [ite_eq_right hw] at h
          obtain ⟨u0, s0, e0, h⟩ := coBind h
          have F0 := frontC_lift (condS_nosplit u (noSplit_mov r d)) e0 hF
          obtain ⟨u1, s1, e1, h⟩ := coBind h
          exact iht _ _ _ _ _ _ h (ihh _ _ _ _ _ _ e1 F0)

/-- The conses of `+whole-need` take no register apart, and only `re-gen` moves. -/
theorem wholeNeed_nosplit : ∀ (ned : Need) (g g' : Comp.Gen TM) (bot : Need) (ops : List Pole),
    wholeNeed ned g = some ((bot, ops), g') → g'.blocks = g.blocks ∧ NoSplit ops
  | Need.none, g, g', bot, ops, h => by unfold wholeNeed at h; cases h
  | Need.lax _ _ _ _, g, g', bot, ops, h => by unfold wholeNeed at h; cases h
  | Need.this r, g, g', bot, ops, h => by
    unfold wholeNeed at h
    have e : some ((Need.this r, ([] : List Pole)), g) = some ((bot, ops), g') := h
    cases e
    exact ⟨rfl, noSplit_nil⟩
  | Need.both r a b, g, g', bot, ops, h => by
    unfold wholeNeed at h
    have e : some ((Need.both r a b, ([] : List Pole)), g) = some ((bot, ops), g') := h
    cases e
    exact ⟨rfl, noSplit_nil⟩
  | Need.pair p q, g, g', bot, ops, h => by
    unfold wholeNeed at h
    obtain ⟨⟨hh, a⟩, g1, h1, h⟩ := bindC_some h
    obtain ⟨⟨tt, b⟩, g2, h2, h⟩ := bindC_some h
    obtain ⟨e1, n1⟩ := wholeNeed_nosplit p g g1 hh a h1
    obtain ⟨e2, n2⟩ := wholeNeed_nosplit q g1 g2 tt b h2
    have h' : (match needTop hh, needTop tt with
      | some rh, some rt => pure (Need.both g2.re hh tt, a ++ b ++ [Pole.con rh rt g2.re])
      | _, _ => crashM : CM TM (Need × List Pole)) ({ g2 with re := g2.re + 1 } : Comp.Gen TM) =
        some ((bot, ops), g') := h
    cases eh : needTop hh with
    | none => rw [eh] at h'; cases h'
    | some rh =>
      cases et : needTop tt with
      | none => rw [eh, et] at h'; cases h'
      | some rt =>
        rw [eh, et] at h'
        have e : some ((Need.both g2.re hh tt, a ++ b ++ [Pole.con rh rt g2.re]),
            ({ g2 with re := g2.re + 1 } : Comp.Gen TM)) = some ((bot, ops), g') := h'
        cases e
        exact ⟨e2.trans e1, noSplit_append (noSplit_append n1 n2)
          (fun p hp => by rw [List.mem_singleton.1 hp]; rfl)⟩

/-- The conses of `+whole-pre` take no register apart, and only `re-gen` moves. -/
theorem wholePre_nosplit : ∀ (ned tar : Need) (kon : List Pole) (g g' : Comp.Gen TM) (bot : Need) (kon' : List Pole),
    wholePre ned tar kon g = some ((bot, kon'), g') → NoSplit kon → g'.blocks = g.blocks ∧ NoSplit kon' := by
  intro ned
  induction ned with
  | none =>
    intro tar kon g g' bot kon' h hk
    simp only [wholePre] at h
    have e : some ((Need.none, kon), g) = some ((bot, kon'), g') := h
    cases e
    exact ⟨rfl, hk⟩
  | this r =>
    intro tar kon g g' bot kon' h hk
    simp only [wholePre] at h
    have e : some ((Need.this r, kon), g) = some ((bot, kon'), g') := h
    cases e
    exact ⟨rfl, hk⟩
  | both r a b _ _ =>
    intro tar kon g g' bot kon' h hk
    simp only [wholePre] at h
    have e : some ((Need.both r a b, kon), g) = some ((bot, kon'), g') := h
    cases e
    exact ⟨rfl, hk⟩
  | lax x r a b _ _ =>
    intro tar kon g g' bot kon' h hk
    simp only [wholePre] at h
    have e : some ((Need.lax x r a b, kon), g) = some ((bot, kon'), g') := h
    cases e
    exact ⟨rfl, hk⟩
  | pair p q ihp ihq =>
    intro tar kon g g' bot kon' h hk
    have two : ∀ (th tt : Need), (do
        let (h, kon1) ← wholePre p th kon
        let (t, kon2) ← wholePre q tt kon1
        pure (Need.pair h t, kon2) : CM TM (Need × List Pole)) g = some ((bot, kon'), g') →
        g'.blocks = g.blocks ∧ NoSplit kon' := by
      intro th tt h
      obtain ⟨⟨hh, k1⟩, g1, h1, h⟩ := bindC_some h
      obtain ⟨⟨t2, k2⟩, g2, h2, h⟩ := bindC_some h
      obtain ⟨e1, n1⟩ := ihp th kon g g1 hh k1 h1 hk
      obtain ⟨e2, n2⟩ := ihq tt k1 g1 g2 t2 k2 h2 n1
      have e : some ((Need.pair hh t2, k2), g2) = some ((bot, kon'), g') := h
      cases e
      exact ⟨e2.trans e1, n2⟩
    have whole : (do
        let (bot, ops) ← wholeNeed (Need.pair p q)
        pure (bot, kon ++ ops) : CM TM (Need × List Pole)) g = some ((bot, kon'), g') →
        g'.blocks = g.blocks ∧ NoSplit kon' := by
      intro h
      obtain ⟨⟨b0, ops⟩, g1, h1, h⟩ := bindC_some h
      obtain ⟨e1, n1⟩ := wholeNeed_nosplit _ g g1 b0 ops h1
      have e : some ((b0, kon ++ ops), g1) = some ((bot, kon'), g') := h
      cases e
      exact ⟨e1, noSplit_append hk n1⟩
    cases tar with
    | none =>
      simp only [wholePre] at h
      have e : some ((Need.pair p q, kon), g) = some ((bot, kon'), g') := h
      cases e
      exact ⟨rfl, hk⟩
    | this d => simp only [wholePre] at h; exact whole h
    | both d th tt => simp only [wholePre] at h; exact whole h
    | lax x d th tt => simp only [wholePre] at h; exact two th tt h
    | pair tp tq => simp only [wholePre] at h; exact two tp tq h

/-- The end of `+coerce-sure` keeps the fronts, and the conses it hands back take no register apart. -/
theorem coerceKon_front {u : Nat → Nat} {g0 : Comp.Gen TM} {sof : Option SoftPart} {top bot : Need} {kon : List Pole}
    {s s' : GenSf TM} {r : Need × List Pole} (h : coerceKon sof top bot kon s = some (r, s')) (hk : NoSplit kon)
    (hF : FrontC u g0 s.g) : FrontC u g0 s'.g ∧ NoSplit r.2 := by
  unfold coerceKon at h
  obtain ⟨s0, s1, e0, h⟩ := coBind h
  have e0' : some (s, s) = some (s0, s1) := e0
  cases e0'
  by_cases hc : (kon.isEmpty || s.g.drop) = true
  · rw [ite_eq_left hc] at h
    have e : some ((top, ([] : List Pole)), s) = some (r, s') := h
    cases e
    exact ⟨hF, noSplit_nil⟩
  · rw [ite_eq_right hc] at h
    cases sof with
    | none =>
      have e : some ((bot, kon), s) = some (r, s') := h
      cases e
      exact ⟨hF, hk⟩
    | some p =>
      obtain ⟨hd, s2, e1, h⟩ := coBind h
      have e1' : (HoonMap.get s.soft p.o).map (fun c => (c.head, s)) = some (hd, s2) := e1
      obtain ⟨c, -, ec⟩ := Option.map_eq_some_iff.mp e1'
      cases ec
      obtain ⟨u1, s3, e2, h⟩ := coBind h
      have e : some ((top, ([] : List Pole)), s3) = some (r, s') := h
      cases e
      exact ⟨frontC_lift (condS_nosplit u hk) e2 hF, noSplit_nil⟩

/-- The conses put in front of a block keep the fronts. -/
theorem konAdd_front {u : Nat → Nat} {g0 : Comp.Gen TM} {o : Nat} {kon : List Pole} {s s' : GenSf TM} {un : Unit}
    (h : konAdd o kon s = some (un, s')) (hk : NoSplit kon) (hF : FrontC u g0 s.g) : FrontC u g0 s'.g := by
  unfold konAdd at h
  by_cases hc : kon.isEmpty = true
  · rw [ite_eq_left hc] at h
    cases h
    exact hF
  · rw [ite_eq_right hc] at h
    exact frontC_lift (condS_nosplit u hk) h hF

/-- **`+coerce-sure` keeps the fronts** (the skeleton of `coerceLazyS_sh`), and the conses that it hands back
take no register apart. -/
theorem coerceLazyS_front {u : Nat → Nat} {g0 : Comp.Gen TM} {ned : Need} {o : Nat} {sur : Sure LS} {less : Cape}
    {s s' : GenSf TM} {r : Need × List Pole} (h : coerceLazyS ned o sur less s = some (r, s'))
    (hF : FrontC u g0 s.g) : FrontC u g0 s'.g ∧ NoSplit r.2 := by
  unfold coerceLazyS at h
  obtain ⟨sof, s0, e0, h⟩ := coBind h
  have e0' : some (HoonMap.get s.sofp o, s) = some (sof, s0) := e0
  cases e0'
  obtain ⟨sane, s0, e0, h⟩ := coBind h
  have es0 : s0 = s := by
    cases hs : HoonMap.get s.sofp o with
    | none =>
      rw [hs] at e0
      cases e0
      rfl
    | some p =>
      rw [hs] at e0
      have e0' : softSane o sur s = some (sane, s0) := e0
      unfold softSane at e0'
      rw [hs] at e0'
      obtain ⟨b, -, eb⟩ := Option.map_eq_some_iff.mp e0'
      cases eb
      rfl
  rw [es0] at h
  by_cases hsn : (!sane) = true
  · rw [ite_eq_left hsn] at h
    cases h
  · rw [ite_eq_right hsn] at h
    obtain ⟨lok, s1, e1, h⟩ := coBind h
    obtain ⟨g1, hg1, rfl⟩ := coLift e1
    obtain ⟨l0, -, el⟩ := Option.map_eq_some_iff.mp hg1
    cases el
    have hpre := laxOpen_nosplit ned sur.ned (looks lok)
    cases hop : laxOpen ned sur.ned (looks lok) with
    | mk opn pre =>
    rw [hop] at hpre
    simp only [hop] at h
    obtain ⟨tl, s2, e2, h⟩ := coBind h
    obtain ⟨tgt, lop⟩ := tl
    obtain ⟨g2, hg2, rfl⟩ := coLift e2
    obtain ⟨eg2, -⟩ := sureRequireLook_sh _ _ _ _ _ hg2
    have hlop := sureRequireLook_nosplit _ _ _ _ _ hg2
    by_cases hcr : ((HoonMap.get s.sofp o).isSome && !(pre ++ lop).isEmpty) = true
    · rw [ite_eq_left hcr] at h
      cases h
    · rw [ite_eq_right hcr] at h
      obtain ⟨u3, s3, e3, h⟩ := coBind h
      have F2 : FrontC u g0 g2 := hF.same (by rw [eg2])
      have F3 := frontC_lift (s := { s with g := g2 }) (condS_nosplit u (noSplit_append hpre hlop)) e3 F2
      obtain ⟨⟨bot, kon⟩, s4, e4, h⟩ := coBind h
      obtain ⟨g4, hg4, rfl⟩ := coLift e4
      obtain ⟨eg4, hkon⟩ := wholePre_nosplit _ _ _ _ _ _ _ hg4 noSplit_nil
      obtain ⟨u5, s5, e5, h⟩ := coBind h
      exact coerceKon_front h hkon (sureLoopS_front _ _ _ _ _ _ _ e5 (F3.same eg4))

/-- The walk over the entries keeps the fronts. -/
theorem walkEntsS_front {u : Nat → Nat} {g0 : Comp.Gen TM} {ned : Need} {less : Cape} :
    ∀ (es : List (LazyEnt LS)) {s s' : GenSf TM} {un : Unit},
      walkEntsS (coerceEntS ned less) es s = some (un, s') → FrontC u g0 s.g → FrontC u g0 s'.g
  | [], s, s', un, h, hF => by
    cases h
    exact hF
  | e :: es, s, s', un, h, hF => by
    unfold walkEntsS at h
    obtain ⟨u1, s1, e1, h⟩ := coBind h
    unfold coerceEntS at e1
    obtain ⟨⟨n2, kon⟩, s2, e2, e1⟩ := coBind e1
    obtain ⟨F2, hkon⟩ := coerceLazyS_front e2 hF
    exact walkEntsS_front es h (konAdd_front e1 hkon F2)

/-- **`+coerce-lazy` keeps the fronts.** -/
theorem coerceLazyLS_front {u : Nat → Nat} {g0 : Comp.Gen TM} {ned : Need} {less : Cape} {o : Nat} {laz : Lazy LS}
    {s s' : GenSf TM} {un : Unit} (h : coerceLazyLS ned less o laz s = some (un, s')) (hF : FrontC u g0 s.g) :
    FrontC u g0 s'.g := by
  unfold coerceLazyLS at h
  obtain ⟨⟨n1, kon⟩, s1, e1, h⟩ := coBind h
  obtain ⟨F1, hkon⟩ := coerceLazyS_front e1 hF
  obtain ⟨u2, s2, e2, h⟩ := coBind h
  exact konAdd_front h hkon (walkEntsS_front laz.ents e2 F1)

/-! ## The end -/

/-- The in-body guard of a front and of a body gives the in-body guard of the two in a row. -/
theorem guardIn_front {a b : List Pole} (ha : GuardIn a) (hb : GuardIn b) : GuardIn (a ++ b) := by
  intro i p s hp hs
  by_cases hi : i < a.length
  · rw [List.getElem?_append_left hi] at hp
    obtain ⟨j, hj, hjc, hjw⟩ := ha i p s hp hs
    refine ⟨j, hj, by rw [List.getElem?_append_left (by omega)]; exact hjc, fun l hl hli q hq => ?_⟩
    rw [List.getElem?_append_left (by omega)] at hq
    exact hjw l hl hli q hq
  · have hi' := Nat.le_of_not_lt hi
    rw [List.getElem?_append_right hi'] at hp
    obtain ⟨j, hj, hjc, hjw⟩ := hb _ p s hp hs
    refine ⟨j + a.length, by omega, by rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel]; exact hjc,
      fun l hl hli q hq => ?_⟩
    rw [List.getElem?_append_right (by omega)] at hq
    exact hjw _ (by omega) (by omega) q hq

/-- **(CEL) behind `+coerce-lazy`, over the context of `proofs/Total`**: the in-body guard of every block, seen
through `unproxy`. -/
theorem celBody_of_ctx {nex : NextL LS} {s1 s3 : GenSf TM} {nedF : Need} {g2 : Comp.Gen TM} {St : List CoStep}
    {cape : Cape} (X : CoCtx nex s1 s3 nedF g2 St)
    (hco : coerceLazyLS nedF cape nex.th.there nex.laz { s1 with g := g2 } = some ((), s3)) : CelBodyW s3.g := by
  have F : FrontC (unproxy s1.g.cond) g2 s3.g :=
    coerceLazyLS_front (s := { s1 with g := g2 }) hco (frontC_refl _ g2)
  intro o b i p r hb hp hs
  rw [X.cond3] at hp ⊢
  obtain ⟨b1, h1, rfl⟩ := X.blk3 hb
  obtain ⟨b0, K, h0, eK, cK⟩ := F o _ hb
  have h0' : HoonMap.get s1.g.blocks o = some b0 := by
    rw [X.g2e] at h0
    exact h0
  rw [h1] at h0'
  cases h0'
  have eKK : K = coP St o := by
    have e : coP St o ++ b1.body = K ++ b1.body := congrArg Blob.body eK
    exact (List.append_cancel_right e).symm
  subst eKK
  have nd : (dsts (coP St o)).Nodup := List.nodup_iff_count.2 fun a => by
    have h1 := coD_ops_req St o 0 a
    have h2 := X.dOne a
    omega
  have fx : ∀ x ∈ dsts (coP St o), unproxy s1.g.cond x = x := by
    intro x hx
    have hn := X.newFix ((X.dClass (mem_coD_ops hx)).imp id fun h => Nat.le_trans X.re2 h)
    unfold unproxy
    rw [hn]
  have G : GuardIn ((coP St o).map (renPole (unproxy s1.g.cond)) ++ b1.body.map (renPole (unproxy s1.g.cond))) :=
    guardIn_front (guardIn_of_splitsIn (cK nd fx _)) (fun i p s hp hs => X.hP.cel o b1 i p s h1 hp hs)
  have eb : (addB (coP St o) b1).body.map (renPole (unproxy s1.g.cond)) =
      (coP St o).map (renPole (unproxy s1.g.cond)) ++ b1.body.map (renPole (unproxy s1.g.cond)) := List.map_append
  rw [eb] at hp ⊢
  exact G i p r hp hs

/-- **(CEL) behind `+coerce-lazy`: `CelLazy` is a theorem.** -/
theorem celLazy : QRetO.CelLazy := by
  intro hel fre env code nm nex s1 cape nedF g2 s3 hes hno hso hh hc hx hrun hpre hcol h3
  obtain ⟨St, X⟩ := coCtx_of_softPre RunSpec.softPre hes hno hso hh hc hx hrun hpre hcol h3
  exact celLocal_of_walkN (celBody_of_ctx X h3) _

/-- **(CEL-N) is a theorem from the walk's premise.** -/
theorem celMember (hWN : WalkPreN) : QRetO.CelMember :=
  celMember_of_lazy hWN (coerceMid_of_softPre RunSpec.softPre) (softMid_of_ned RunSpec.softPre) pesMid
    RunSpec.softPre celLazy

end Opt
end SkaModel
end Formalization
