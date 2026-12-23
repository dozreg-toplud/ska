import lemmas.Run.BellsWalk
import lemmas.Run.Model.Ska.Member
import lemmas.Fin.FinMono

/-! # Behind the walk: the finish keeps the bells (track SC, 2026-12-23)

The steps of `finish` of `member` and of `+compile-unary` behind `+run`: `+kerf`, `+coerce-lazy`, `+soft-done`
(`+soft-emit` of each open soft call: ops with the bell of the entry), the load of the baked registers,
`+coerce-soft` (the pessimized finish: a jump to the function itself, `jumpOpR b`), `+to-straight` (blocks
renamed, their bells kept).  One lemma `ok_foo` per definition, in the order of dependency; then the plain forms
`memberDone_bells`, `unaryDone_bells`. -/

set_option linter.unusedSectionVars false

namespace Formalization.SkaModel.BL

open Nock Formalization.SkaModel Formalization.SkaModel.Comp Formalization.SkaModel.RunSpec
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.Compiler (TreapMap)

variable {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map] {P : Bell → Prop}

/-- A value of a product type that is a variable: by its parts. -/
@[bl_simp] theorem ok_prod {α β : Type} [Ok α] [Ok β] (p : α × β) : Ok.ok P p ↔ (Ok.ok P p.1 ∧ Ok.ok P p.2) :=
  Iff.rfl

theorem ok_foldrM {σ β γ : Type} {I : σ → Prop} [Ok β] {f : γ → β → StateT σ Option β} {b : β} {l : List γ}
    (hb : Ok.ok P b) (hs : ∀ x b, Ok.ok P b → Keeps P I (f x b)) : Keeps P I (l.foldrM f b) := by
  induction l with
  | nil => exact Keeps.pure hb
  | cons x l ih => rw [List.foldrM_cons]; exact Keeps.bind ih (fun b hb => hs x b hb)

/-! ## `+coerce-soft` -/

/-- The local gate `go` of the two cell branches is opened (`zetaDelta`), then walked.

(By induction on the ordered need and not by `fun_induction`, here and at `softWalkM`, `softCutsM`, `sureLoopS`:
the unfolding induction principle of a definition makes Lean generate auxiliary DEFINITIONS under the names of the
`match`es of the model, and two files that do not import each other and both generate one cannot be imported
together.  The six such places of this track are proved by plain induction; `unfold` and `split` generate
theorems only, which may be generated twice.) -/
theorem ok_coerceSoftW : Ok.ok P (@Comp.coerceSoftW Map) := by
  intro np hnp
  induction np with
  | _ => (repeat intro _); unfold Comp.coerceSoftW; (try dsimp only); bl_run <;> (dsimp +zetaDelta only; bl_run)

theorem ok_softConsM : Ok.ok P (@Comp.softConsM Map) := by bl_rec Comp.softConsM

/-- `+coerce-soft`: the block `fail` jumps to the function itself, `jumpOpR b`. -/
theorem ok_coerceSoftM : Ok.ok P (@Comp.coerceSoftM Map _) := by bl_def Comp.coerceSoftM

/-! ## `+to-straight` -/

theorem ok_rewriteInputGo : Ok.ok P (@Comp.rewriteInputGo Map) := by bl_rec Comp.rewriteInputGo

/-- A raw step: the assertion, then `rewriteInputGo`. -/
theorem ok_rewriteInput : Ok.ok P (@Comp.rewriteInput Map) := fun rr hrr ned _ => ⟨fun s a s' e hi => by
  unfold rewriteInput at e
  split at e
  · exact (ok_rewriteInputGo rr hrr ned trivial).keep s a s' e hi
  · exact nomatch e⟩

/-- A raw step that hands back a register. -/
theorem ok_rer : Ok.ok P (@Comp.rer Map _) := fun _ _ _ _ _ _ _ _ _ _ =>
  ⟨fun s a s' e _ => ⟨trivial, trivial⟩⟩

theorem ok_rewritePar : Ok.ok P (@Comp.rewritePar Map) := by bl_def Comp.rewritePar

/-- `+rewrite-op`: the registers are renamed, the bell is kept. -/
theorem ok_rewriteOp : Ok.ok P (@Comp.rewriteOp Map) := by bl_def Comp.rewriteOp

theorem ok_rewriteBody : Ok.ok P (@Comp.rewriteBody Map) := by bl_def Comp.rewriteBody

theorem ok_rewriteArgs : Ok.ok P (@Comp.rewriteArgs Map) := by bl_def Comp.rewriteArgs

theorem ok_liftR {α : Type} [Ok α] {x : Option α} (h : Ok.ok P x) :
    Keeps P (fun _ : Nat × Map Nat => True) (liftR x) := Keeps.optMap h

theorem ok_rewriteJump : Ok.ok P (@Comp.rewriteJump Map _) := by bl_def Comp.rewriteJump

theorem ok_rewriteHop : Ok.ok P (@Comp.rewriteHop Map _) := by bl_def Comp.rewriteHop

/-- `+rewrite-fin`: the registers are renamed, the jumps chased, the bell is kept. -/
theorem ok_rewriteFin : Ok.ok P (@Comp.rewriteFin Map _) := by bl_def Comp.rewriteFin

theorem ok_rewriteBlob : Ok.ok P (@Comp.rewriteBlob Map _) := by bl_def Comp.rewriteBlob

/-- The fold of the map path: every block of the result is `rewriteBlob` of a block of the input. -/
theorem mapBlocks_bells [HoonMapKeys Map] {rr : Nat → RM Map Nat} (hrr : Ok.ok P rr) {bs : Map Blob}
    (h : BellsB P bs) (st0 : Nat × Map Nat) {new : Map Blob} (e : mapBlocks rr bs st0 = some new) :
    BellsB P new := by
  unfold mapBlocks at e
  obtain ⟨x0, e1, rfl⟩ := Option.map_eq_some_iff.1 e
  have key : ∀ (l : List Nat) (acc : Option (Map Blob × (Nat × Map Nat))),
      (∀ x, acc = some x → BellsB P x.1) → ∀ x,
      l.foldl (fun acc k => acc.bind fun (new, st) =>
        (HoonMap.get bs k).bind fun b =>
          if k ≠ 0 ∧ bypassable true b then some (new, st) else
          (rewriteBlob rr bs b st).map fun (b1, st1) => (HoonMap.put new k b1, st1)) acc = some x →
      BellsB P x.1 := by
    intro l
    induction l with
    | nil => intro acc ha x e; exact ha x e
    | cons k l ih =>
      intro acc ha x e
      rw [List.foldl_cons] at e
      refine ih _ ?_ x e
      intro y e'
      cases acc with
      | none => exact nomatch e'
      | some a0 =>
        obtain ⟨new0, s0⟩ := a0
        obtain ⟨b, hg, e'⟩ := Option.bind_eq_some_iff.1 (show (HoonMap.get bs k).bind _ = some y from e')
        split at e'
        · cases e'; exact ha _ rfl
        · obtain ⟨⟨b1, st1⟩, hr, e'⟩ := Option.map_eq_some_iff.1 e'
          cases e'
          exact (ha _ rfl).put ((ok_rewriteBlob rr hrr bs trivial b (h k b hg)).keep _ _ _ hr trivial).2
  exact key (HoonMapKeys.keys bs) (some (HoonMap.empty, st0)) (fun x e => by cases e; exact BellsB.empty P) x0 e1

/-- `+chase-fin`: the jumps are chased and the registers renamed, the bell is kept. -/
theorem chaseFin_ok (bs : Map Blob) (ren : Nat → Nat) {t t' : Termin} (h : finOK P t)
    (e : chaseFin bs ren t = some t') : finOK P t' := by
  unfold chaseFin at e
  split at e
  all_goals first
    | (cases e; exact h)
    | (cases e; done)
    | (obtain ⟨z', -, e⟩ := Option.bind_eq_some_iff.1 e
       obtain ⟨o', -, e⟩ := Option.bind_eq_some_iff.1 e
       cases e; trivial)
    | (obtain ⟨z', -, e⟩ := Option.bind_eq_some_iff.1 e
       cases e; trivial)

/-- The renaming of an op keeps its bell. -/
theorem renPole_ok (ren : Nat → Nat) {p : Pole} (h : opOK P p) : opOK P (renPole ren p) := by
  cases p <;> exact h

/-- One kept block: renamed, its terminator chased. -/
theorem keepBlock_ok (bs : Map Blob) (ren : Nat → Nat) (k : Nat) {b b1 : Blob} (hb : blobOK P b)
    (e : keepBlock bs ren k b = some (some b1)) : blobOK P b1 := by
  unfold keepBlock at e
  split at e
  · cases e
  · obtain ⟨fin, hf, e⟩ := Option.map_eq_some_iff.1 e
    cases e
    exact ⟨chaseFin_ok bs ren hb.1 hf, fun p hp => by
      obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
      exact renPole_ok ren (hb.2 q hq)⟩

/-- The fold of the renaming path: every block of the result is `keepBlock` of a block of the input. -/
theorem renameBlocks_bells [HoonMapKeys Map] {bs : Map Blob} (ren : Nat → Nat) (h : BellsB P bs)
    {new : Map Blob} (e : renameBlocks bs ren = some new) : BellsB P new := by
  unfold renameBlocks at e
  have key : ∀ (l : List Nat) (acc : Option (Map Blob)), (∀ m, acc = some m → BellsB P m) → ∀ m,
      l.foldl (fun acc k => acc.bind fun new =>
        (HoonMap.get bs k).bind fun b => (keepBlock bs ren k b).map fun kb =>
          match kb with
          | Option.none => new
          | some b1 => HoonMap.put new k b1) acc = some m → BellsB P m := by
    intro l
    induction l with
    | nil => intro acc ha m e; exact ha m e
    | cons k l ih =>
      intro acc ha m e
      rw [List.foldl_cons] at e
      refine ih _ ?_ m e
      intro m' e'
      cases acc with
      | none => exact nomatch e'
      | some new0 =>
        obtain ⟨b, hg, e'⟩ := Option.bind_eq_some_iff.1 (show (HoonMap.get bs k).bind _ = some m' from e')
        obtain ⟨kb, hk, e'⟩ := Option.map_eq_some_iff.1 e'
        cases kb with
        | none => cases e'; exact ha _ rfl
        | some b1 => cases e'; exact (ha _ rfl).put (keepBlock_ok bs ren k (h k b hg) hk)
  exact key (HoonMapKeys.keys bs) (some HoonMap.empty) (fun m e => by cases e; exact BellsB.empty P) new e

/-- **`+to-straight` keeps the bells**: every block of the straight is a block of the input, renamed. -/
theorem toStraightF_bells [HoonMapKeys Map] {cond : Map (Nat × List Nat)} {blocks : Map Blob} {ned : Need}
    {o : Nat} {s : Straight Map} (h : BellsB P blocks) (e : toStraightF cond blocks ned o = some s) :
    BellsB P s.blocks := by
  unfold toStraightF at e
  dsimp only at e
  obtain ⟨start, hg, e⟩ := Option.bind_eq_some_iff.1 e
  have hbs : BellsB P (HoonMap.put (HoonMap.del blocks o) 0 start) := (h.del o).put (h o start hg)
  obtain ⟨⟨input, st⟩, hi, e⟩ := Option.bind_eq_some_iff.1 e
  obtain ⟨nargs, hn, e⟩ := Option.bind_eq_some_iff.1 e
  split at e
  · obtain ⟨new, hr, e⟩ := Option.map_eq_some_iff.1 e
    cases e; exact renameBlocks_bells _ hbs hr
  · obtain ⟨new, hr, e⟩ := Option.map_eq_some_iff.1 e
    cases e
    exact mapBlocks_bells (ok_rer _ trivial _ trivial _ trivial _ (fun _ _ => trivial)) hbs _ hr

/-! ## `+soft-done` -/

theorem ok_softDoneL : Ok.ok P (@Comp.softDoneL Map) := by bl_rec Comp.softDoneL

/-- A block that is there is a block of the map. -/
theorem ok_blobAt : Ok.ok P (@Comp.blobAt Map _) := fun o _ => ⟨fun g a g' e hi => by
  unfold blobAt at e
  obtain ⟨b, hg, e⟩ := Option.map_eq_some_iff.1 e
  cases e; exact ⟨hi, hi o _ hg⟩⟩

theorem ok_softWalkM : Ok.ok P (@Comp.softWalkM Map _) := by
  intro src hsrc ned hned
  induction ned generalizing src with
  | _ => (repeat intro _); unfold Comp.softWalkM; (try dsimp only); bl_run

theorem ok_softWalksM : Ok.ok P (@Comp.softWalksM Map _) := by bl_def Comp.softWalksM

/-- The `%mean` branch of `+soft-emit`: the epilogue's ops (its `%hme` among them) are moved. -/
theorem ok_softEmitMean : Ok.ok P (@Comp.softEmitMean Map _) := by bl_def Comp.softEmitMean

theorem ok_softTry : Ok.ok P (@Comp.softTry Map _) := by bl_def Comp.softTry

theorem ok_softFlagLoop : Ok.ok P (@Comp.softFlagLoop Map _) := by bl_rec Comp.softFlagLoop

theorem ok_reN : Ok.ok P (@Comp.reN Map) := by bl_rec Comp.reN

theorem ok_softFlag : Ok.ok P (@Comp.softFlag Map _) := by bl_def Comp.softFlag

/-- The local step `go` of the cell branches is opened (`zetaDelta`), then walked. -/
theorem ok_softCutM : Ok.ok P (@Comp.softCutM Map) := by
  (repeat intro _); fun_induction Comp.softCutM <;> bl_run <;> (dsimp +zetaDelta only; bl_run)

theorem ok_softCutsM : Ok.ok P (@Comp.softCutsM Map _) := by
  intro axs haxs sur hsur k hk l hl
  induction l with
  | _ => (repeat intro _); unfold Comp.softCutsM; (try dsimp only); bl_run

/-- The moves of the parts the callee takes whole: `%mov` only. -/
@[bl_simp] theorem ok_softMoves (tops : List (Nat × Nat × Need)) : Ok.ok P (softMoves tops) = True :=
  eq_true (fun p hp => by
    unfold softMoves at hp
    obtain ⟨⟨q, r, ned⟩, -, hx⟩ := List.mem_filterMap.1 hp
    cases ned <;> (try dsimp only at hx) <;>
      first | (cases hx; done) | (split at hx <;> first | (cases hx; done) | (cases hx; trivial)))

/-- A block that is there, of the asserted form, is a block of the map. -/
theorem ok_hopOf : Ok.ok P (@Comp.hopOf Map _) := fun o _ body _ => ⟨fun g a g' e hi => by
  unfold hopOf at e
  obtain ⟨b, hg, e⟩ := Option.bind_eq_some_iff.1 e
  split at e
  · split at e
    · split at e
      · cases e; exact ⟨hi, hi o b hg, trivial⟩
      · exact nomatch e
    · exact nomatch e
  · exact nomatch e⟩

/-- **`+soft-emit`**: every call op, call end and jump it writes has the bell of the entry. -/
theorem ok_softEmit [HoonMapKeys Map] : Ok.ok P (@Comp.softEmit Map _ _) := by bl_def Comp.softEmit

/-- **`+soft-done` keeps the bells**: `+soft-emit` of every entry of `soft.gen`, whose bells are in `P`. -/
theorem softDone_bells [HoonMapKeys Map] {tapS : Map SoftCall → List (Nat × SoftCall)}
    (htap : ∀ m o c, (o, c) ∈ tapS m → HoonMap.get m o = some c) {st : GenSf Map} {g : Gen Map}
    (hi : InvS P st) (e : softDone softEmit tapS st = some g) : BellsB P g.blocks := by
  unfold softDone at e
  split at e
  · cases e; exact hi.1
  · obtain ⟨⟨u, g'⟩, h, e⟩ := Option.map_eq_some_iff.1 e
    cases e
    exact ((ok_softDoneL softEmit ok_softEmit (tapS st.soft)
      (fun x hx => ⟨trivial, hi.2 x.1 x.2 (htap _ _ _ hx)⟩)).keep st.g u g' h hi.1).1

/-! ## `+coerce-lazy` -/

theorem ok_sureNoneS : Ok.ok P (@Comp.sureNoneS Map _) := by bl_def Comp.sureNoneS

theorem ok_sureLoopS : Ok.ok P (@Comp.sureLoopS Map _) := by
  intro o ho blk hblk sof hsof up hup x hx ned hned
  induction ned generalizing up x with
  | _ => (repeat intro _); unfold Comp.sureLoopS; (try dsimp only); bl_run

/-- `+lax-open` on one path: the ops in front are those of `laxPartsOps`. -/
theorem laxOpenPath_ok (n t : Need) (axe : Nat) (lop : List Pole) (h : Ok.ok P lop) :
    Ok.ok P (laxOpenPath n t axe lop).2 := by
  fun_induction laxOpenPath n t axe lop <;>
    first
    | exact h
    | (rename_i ih; exact ih h)
    | (rename_i ih; exact ih ((ok_append _ _).2 ⟨of_eq_true (ok_laxPartsOps _ _), h⟩))

/-- `+lax-open`: the ops are those of `laxPartsOps`. -/
theorem laxOpen_ok (ned tgt : Need) (lok : List Nat) : Ok.ok P (laxOpen ned tgt lok).2 := by
  unfold laxOpen
  have key : ∀ (l : List Nat) (acc : Need × List Pole), Ok.ok P acc.2 →
      Ok.ok P (l.foldl (fun acc axe => laxOpenPath ned acc.1 axe acc.2) acc).2 := by
    intro l
    induction l with
    | nil => intro acc h; exact h
    | cons x l ih => intro acc h; exact ih _ (laxOpenPath_ok _ _ _ _ h)
  exact key _ _ (fun _ h => nomatch h)

/-- The form the walk meets: `laxOpen` matched against a pair. -/
theorem laxOpen_eq {ned tgt : Need} {lok : List Nat} {t : Need} {lop : List Pole}
    (e : laxOpen ned tgt lok = (t, lop)) : Ok.ok P lop := by
  have h := laxOpen_ok (P := P) ned tgt lok
  rw [e] at h; exact h

theorem ok_coerceLazyS : Ok.ok P (@Comp.coerceLazyS S _ Map _) := by
  bl_def Comp.coerceLazyS
  all_goals exact laxOpen_eq (by assumption)

theorem ok_coerceLazyLS : Ok.ok P (@Comp.coerceLazyLS S _ Map _) := by bl_def Comp.coerceLazyLS

/-! ## `finish` of `member`, and `+compile-unary` -/

/-- `+collapse-shape`: a raw step, the registers by `needOrdAllocRegs`. -/
theorem ok_collapseShapeS : Ok.ok P (@Comp.collapseShapeS S _ Map) := fun nex _ less _ => ⟨fun g a g' e hi => by
  unfold collapseShapeS at e
  split at e
  · exact nomatch e
  · obtain ⟨ord, -, e⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨⟨nedF, g1⟩, h, e⟩ := Option.map_eq_some_iff.1 e
    cases e
    exact ⟨((ok_needOrdAllocRegs ord trivial).keep g _ _ h hi).1, OkTriv.triv _ _⟩⟩

/-- The end of `finish`: `+to-straight`, behind `+coerce-soft` at a pessimized need (the jump to the function
itself). -/
theorem finPes_bells [HoonMapKeys Map] (ring : Bell → Option Noun) {pes : Option (Bell × NeedOrd)}
    (hp : ∀ x, pes = some x → P x.1) (ned : Need) (o : Nat) {g : Gen Map} {s : Straight Map}
    (h : BellsB P g.blocks) (e : finPes ring pes ned o g = some s) : BellsB P s.blocks := by
  unfold finPes at e
  split at e
  · exact toStraightF_bells h e
  · rename_i b np
    obtain ⟨⟨⟨nd, first⟩, g'⟩, hc, e⟩ := Option.bind_eq_some_iff.1 e
    exact toStraightF_bells
      ((ok_coerceSoftM b (hp _ rfl) (ring b) (OkTriv.triv _ _) np trivial ned trivial o trivial).keep g _ g' hc h).1 e

/-- **`finish` of `member` keeps the bells**; the pessimized finish adds a jump to `b`. -/
theorem finishS_bells [HoonMapKeys Map] (ring : Bell → Option Noun) {tapS : Map SoftCall → List (Nat × SoftCall)}
    (htap : ∀ m o c, (o, c) ∈ tapS m → HoonMap.get m o = some c) {b : Bell} (hb : P b) (cape : Cape)
    (r : MemRes S) (pes : Option NeedOrd) {st : GenSf Map} {s : Straight Map} (hi : InvS P st)
    (e : finishS ring tapS b cape r pes st = some s) : BellsB P s.blocks := by
  unfold finishS at e
  obtain ⟨⟨u, g3⟩, h1, e⟩ := Option.bind_eq_some_iff.1 e
  obtain ⟨g3', h2, e⟩ := Option.bind_eq_some_iff.1 e
  obtain ⟨⟨u', g4⟩, h3, e⟩ := Option.bind_eq_some_iff.1 e
  have i3 := ((ok_coerceLazyLS r.nedFinal trivial cape trivial r.o trivial r.laz (OkTriv.triv _ _)).keep st _ g3 h1 hi).1
  have i3' := softDone_bells htap i3 h2
  have i4 := ((ok_addOps r.o trivial (r.bak.2.map fun (reg, v) => Pole.imm v reg)
    (fun p hp => by obtain ⟨x, -, rfl⟩ := List.mem_map.1 hp; trivial)).keep g3' _ g4 h3 i3').1
  refine finPes_bells ring (fun x hx => ?_) _ _ i4 e
  cases pes with
  | none => exact nomatch hx
  | some np => cases hx; exact hb

/-- The run of `member`: from the empty state, the walk and `+collapse-shape`. -/
theorem memberRes_bells {env : CallEnv} {snd : Nomm → NeedOrd → Bool} {nm : Nomm} {less : Sock} {r : MemRes LS}
    {st : GenSf TM} (hnm : nommOK P nm) (e : memberRes env snd nm less = some (r, st)) : InvS P st := by
  unfold memberRes at e
  split at e
  · cases e
  · obtain ⟨⟨nex, g1⟩, h1, e⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨⟨⟨nedF, laz, o⟩, g2⟩, h2, e⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨bak, h3, e⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨sur, h4, e⟩ := Option.map_eq_some_iff.1 e
    cases e
    have i1 := walkBells false env snd Option.none nm _ _ _ g1 nex h1 hnm (fun _ h => nomatch h)
      (BellsB.empty P) (SoftB.empty P)
    exact ⟨((ok_collapseShapeS nex (OkTriv.triv _ _) _ trivial).keep g1.g _ g2 h2 i1.1).1, i1.2⟩

/-- **`member` at `%done` keeps the bells**: every bell of the straight of the function `b` whose inlined nomm
is `nm` is the callee of a direct call or the bell of a `%mean` of `nm`, or `b` itself (the pessimized
finish). -/
theorem memberDone_bells {env : CallEnv} {snd : Nomm → NeedOrd → Bool} {b : Bell} {nm : Nomm} {keep : Bool}
    {was prev : Option NeedOrd} {topB : NeedOrd} {out : MemOut TM} (hnm : nommOK P nm) (hb : P b)
    (e : memberDone env snd b nm keep was prev topB = some out) : BellsB P out.str.blocks := by
  unfold memberDone at e
  split at e
  · cases e
  · obtain ⟨⟨r, st⟩, h1, e⟩ := Option.bind_eq_some_iff.1 e
    have hi := memberRes_bells hnm h1
    dsimp only at e
    split at e
    · obtain ⟨s, h2, e⟩ := Option.map_eq_some_iff.1 e
      cases e
      exact finishS_bells env.ring (fun m o c h => (TreapMap.mem_tap m o c).1 h) hb _ r _ hi h2
    · obtain ⟨np, h2, e⟩ := Option.bind_eq_some_iff.1 e
      obtain ⟨s, h3, e⟩ := Option.map_eq_some_iff.1 e
      cases e
      exact finishS_bells env.ring (fun m o c h => (TreapMap.mem_tap m o c).1 h) hb _ r _ hi h3

/-- **`+compile-unary` keeps the bells**: every bell of the straight by subject of a function whose nomm is `nm`
is the callee of a direct call or the bell of a `%mean` of `nm`. -/
theorem unaryDone_bells {env : CallEnv} {snd : Nomm → NeedOrd → Bool} {nm : Nomm} {s : Straight TM}
    (hnm : nommOK P nm) (e : unaryDone env snd nm = some s) : BellsB P s.blocks := by
  unfold unaryDone at e
  obtain ⟨⟨nex, s1⟩, h1, e⟩ := Option.bind_eq_some_iff.1 e
  obtain ⟨⟨⟨o, sub⟩, s2⟩, h2, e⟩ := Option.bind_eq_some_iff.1 e
  have i1 := walkBells true env snd Option.none nm _ _ _ s1 nex h1 hnm (fun _ h => nomatch h)
    (BellsB.empty P) (SoftB.empty P)
  have i2 := ((ok_kerfS nex (OkTriv.triv _ _)).keep s1 _ s2 h2 i1).1
  exact toStraightF_bells i2.1 e

end Formalization.SkaModel.BL

#print axioms Formalization.SkaModel.BL.memberDone_bells
#print axioms Formalization.SkaModel.BL.unaryDone_bells
