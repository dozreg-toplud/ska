import proofs.Sound.Run.RetsEmitWalk
import proofs.Model.Ska.Member
import proofs.Link.Hoon.TreapList

/-! # Behind the walk: the finish keeps the clause of products in parts

The steps of `finish` of `member` and of `+compile-unary` behind `+run`, one lemma per definition (the text of
`proofs/Sound/Run/BellsFinish.lean`).  `+soft-emit` is the one that writes a call with parts: the entry holds the shape
of the callee (`softOK`).  `+to-straight` renames registers, which the clause does not read.

This file does not import `proofs/Sound/Compile/FinMono.lean`, so `+compile-unary` stands here in its text
(`unary_rets`).  It and `BellsFinish` do not import each other, so no proof here goes by `fun_induction`: that would
make the same auxiliary definitions twice. -/

set_option linter.unusedSectionVars false

namespace Formalization.SkaModel.RW

open Nock Formalization.SkaModel Formalization.SkaModel.Comp Formalization.SkaModel.RunSpec
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.Opt (opCls)
open Formalization.Compiler (TreapMap)

variable {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map] {P : Par}

/-- A value of a product type that is a variable: by its parts. -/
@[rw_simp] theorem ok_prod {α β : Type} [Ok α] [Ok β] (p : α × β) : Ok.ok P p ↔ (Ok.ok P p.1 ∧ Ok.ok P p.2) :=
  Iff.rfl

theorem ok_foldrM {σ β γ : Type} {I : σ → Prop} [Ok β] {f : γ → β → StateT σ Option β} {b : β} {l : List γ}
    (hb : Ok.ok P b) (hs : ∀ x b, Ok.ok P b → Keeps P I (f x b)) : Keeps P I (l.foldrM f b) := by
  induction l with
  | nil => exact Keeps.pure hb
  | cons x l ih => rw [List.foldrM_cons]; exact Keeps.bind ih (fun b hb => hs x b hb)

/-- The first of a pair. -/
theorem ok_fst {α β : Type} [Ok α] [Ok β] {p : α × β} (h : Ok.ok P p) : Ok.ok P p.1 := h.1

/-! ## `+coerce-soft` -/

/-- The ops are the conses of the cells. -/
theorem ok_wholeNeed : Ok.ok P (@Comp.wholeNeed Map) := by
  intro ned
  induction ned <;> intro _ <;> unfold Comp.wholeNeed <;> rw_run

/-- The local gate `go` of the two cell branches is opened (`zetaDelta`), then walked.

(By induction on the ordered need and not by `fun_induction`, here and at `softWalkM`, `softCutsM`, `sureLoopS`: the
unfolding induction principle of a definition makes Lean generate auxiliary DEFINITIONS under the names of the
`match`es of the model, and two files that do not import each other and both generate one cannot be imported together.
The six such places are proved by plain induction; `unfold` and `split` generate theorems only, which may be generated
twice.) -/
theorem ok_coerceSoftW : Ok.ok P (@Comp.coerceSoftW Map) := by
  intro np hnp
  induction np with
  | _ => (repeat intro _); unfold Comp.coerceSoftW; (try dsimp only); rw_run <;> ((try dsimp +zetaDelta only); rw_run)

theorem ok_softConsM : Ok.ok P (@Comp.softConsM Map) := by
  intro tom _ ned
  induction ned <;> (repeat intro _) <;> unfold Comp.softConsM <;> split <;> (try dsimp only) <;> rw_run

/-- `+coerce-soft`: the block `fail` is `+soft-back` in the shape of the function. -/
theorem ok_coerceSoftM {mine : Rets} (hm : mine = P.s) {b : Bell} {rin : Option Ring} {np : NeedOrd} {ned : Need}
    {o : Nat} : Keeps P (InvG P) (Comp.coerceSoftM mine b rin np ned o : CM Map (Need × Nat)) := by
  unfold Comp.coerceSoftM
  rw_run

/-! ## `+to-straight` -/

theorem val_mapM {σ α β : Type} {f : α → StateT σ Option β} {γ : Type} {p : α → γ} {q : β → γ}
    (h : ∀ a, Val (fun b => q b = p a) (f a)) : ∀ l : List α, Val (fun l' => l'.map q = l.map p) (l.mapM f)
  | [] => by rw [List.mapM_nil]; exact Val.pure rfl
  | a :: l => by
    rw [List.mapM_cons]
    exact Val.bind (h a) fun b hb => Val.bind (val_mapM h l) fun bs hbs => Val.pure (by simp [hb, hbs])

/-- `+rewrite-par` keeps the number of registers. -/
theorem val_rewritePar (rr : Nat → RM Map Nat) (v : List Nat) :
    Val (fun v' => v'.length = v.length) (Comp.rewritePar rr v) := fun s a s' e => by
  have h := val_mapM (f := rr) (p := fun _ => ()) (q := fun _ => ()) (fun _ => fun _ _ _ _ => rfl) v s a s' e
  simpa using congrArg List.length h

/-- `+rewrite-op`: the registers are renamed, the class is kept. -/
theorem val_rewriteOp (rr : Nat → RM Map Nat) (p : Pole) :
    Val (fun p' => opCls p' = opCls p) (Comp.rewriteOp rr p) := by
  cases p <;> unfold Comp.rewriteOp <;> (repeat refine Val.bind Val.any fun _ _ => ?_) <;> exact Val.pure rfl

theorem val_rewriteBody (rr : Nat → RM Map Nat) (l : List Pole) :
    Val (fun l' => l'.map opCls = l.map opCls) (Comp.rewriteBody rr l) := val_mapM (val_rewriteOp rr) l

/-- `+rewrite-fin`: the registers are renamed, the jumps chased, what the clause reads is kept. -/
theorem val_rewriteFin (rr : Nat → RM Map Nat) (bs : Map Blob) {t : Termin} (h : finOK P t) :
    Val (fun t' => finOK P t') (Comp.rewriteFin rr bs t) := by
  cases t with
  | dox v n =>
    unfold Comp.rewriteFin
    refine Val.bind (val_rewritePar rr v) fun v' hv => ?_
    split
    · exact fun _ _ _ e => nomatch e
    · have h' := (finOK_dox v n).mp h
      exact Val.pure ((finOK_dox v' n).mpr ⟨h'.1, hv.trans h'.2⟩)
  | lti => exact Val.none
  | bom o =>
    cases o <;> unfold Comp.rewriteFin <;> (repeat refine Val.bind Val.any fun _ _ => ?_) <;> exact Val.pure rfl
  | _ => unfold Comp.rewriteFin; (repeat refine Val.bind Val.any fun _ _ => ?_); exact Val.pure h

theorem val_rewriteBlob (rr : Nat → RM Map Nat) (bs : Map Blob) {b : Blob} (h : blobOK P b) :
    Val (fun b' => blobOK P b') (Comp.rewriteBlob rr bs b) := by
  unfold Comp.rewriteBlob
  refine Val.bind Val.any fun _ _ => Val.bind (val_rewriteBody rr b.body) fun l hl =>
    Val.bind (val_rewriteFin rr bs h.1) fun t ht => Val.pure ⟨ht, ?_⟩
  exact (rtlGo_cls P.R l b.body 1 0 hl).trans h.2

/-- The fold of the map path: every block of the result is `rewriteBlob` of a block of the input. -/
theorem mapBlocks_rets [HoonMapKeys Map] {rr : Nat → RM Map Nat} {bs : Map Blob}
    (h : BlocksOK P bs) (st0 : Nat × Map Nat) {new : Map Blob} (e : mapBlocks rr bs st0 = some new) :
    BlocksOK P new := by
  unfold mapBlocks at e
  obtain ⟨x0, e1, rfl⟩ := Option.map_eq_some_iff.1 e
  have key : ∀ (l : List Nat) (acc : Option (Map Blob × (Nat × Map Nat))),
      (∀ x, acc = some x → BlocksOK P x.1) → ∀ x,
      l.foldl (fun acc k => acc.bind fun (new, st) =>
        (HoonMap.get bs k).bind fun b =>
          if k ≠ 0 ∧ bypassable true b then some (new, st) else
          (rewriteBlob rr bs b st).map fun (b1, st1) => (HoonMap.put new k b1, st1)) acc = some x →
      BlocksOK P x.1 := by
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
          exact (ha _ rfl).put (val_rewriteBlob rr bs (h k b hg) _ _ _ hr)
  exact key (HoonMapKeys.keys bs) (some (HoonMap.empty, st0)) (fun x e => by cases e; exact BlocksOK.empty P) x0 e1

/-- `+chase-fin`: the jumps are chased and the registers renamed, what the clause reads is kept. -/
theorem chaseFin_ok (bs : Map Blob) (ren : Nat → Nat) {t t' : Termin} (h : finOK P t)
    (e : chaseFin bs ren t = some t') : finOK P t' := by
  unfold chaseFin at e
  split at e
  all_goals first
    | (cases e; exact h)
    | (cases e; done)
    | (cases e; have h' := (finOK_dox _ _).mp h; exact (finOK_dox _ _).mpr ⟨h'.1, (List.length_map _).trans h'.2⟩)
    | (obtain ⟨z', -, e⟩ := Option.bind_eq_some_iff.1 e
       obtain ⟨o', -, e⟩ := Option.bind_eq_some_iff.1 e
       cases e; rfl)
    | (obtain ⟨z', -, e⟩ := Option.bind_eq_some_iff.1 e
       cases e; rfl)

/-- The renaming of an op keeps its class. -/
theorem renPole_cls (ren : Nat → Nat) (p : Pole) : opCls (renPole ren p) = opCls p := by
  cases p <;> rfl

/-- One kept block: renamed, its terminator chased. -/
theorem keepBlock_ok (bs : Map Blob) (ren : Nat → Nat) (k : Nat) {b b1 : Blob} (hb : blobOK P b)
    (e : keepBlock bs ren k b = some (some b1)) : blobOK P b1 := by
  unfold keepBlock at e
  split at e
  · cases e
  · obtain ⟨fin, hf, e⟩ := Option.map_eq_some_iff.1 e
    cases e
    refine ⟨chaseFin_ok bs ren hb.1 hf, (rtlGo_cls P.R _ b.body 1 0 ?_).trans hb.2⟩
    rw [List.map_map]
    exact List.map_congr_left fun p _ => renPole_cls ren p

/-- The fold of the renaming path: every block of the result is `keepBlock` of a block of the input. -/
theorem renameBlocks_rets [HoonMapKeys Map] {bs : Map Blob} (ren : Nat → Nat) (h : BlocksOK P bs)
    {new : Map Blob} (e : renameBlocks bs ren = some new) : BlocksOK P new := by
  unfold renameBlocks at e
  have key : ∀ (l : List Nat) (acc : Option (Map Blob)), (∀ m, acc = some m → BlocksOK P m) → ∀ m,
      l.foldl (fun acc k => acc.bind fun new =>
        (HoonMap.get bs k).bind fun b => (keepBlock bs ren k b).map fun kb =>
          match kb with
          | Option.none => new
          | some b1 => HoonMap.put new k b1) acc = some m → BlocksOK P m := by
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
  exact key (HoonMapKeys.keys bs) (some HoonMap.empty) (fun m e => by cases e; exact BlocksOK.empty P) new e

/-- **`+to-straight` keeps the clause**: every block of the straight is a block of the input, renamed. -/
theorem toStraightF_rets [HoonMapKeys Map] {cond : Map (Nat × List Nat)} {blocks : Map Blob} {ned : Need}
    {o : Nat} {s : Straight Map} (h : BlocksOK P blocks) (e : toStraightF cond blocks ned o = some s) :
    BlocksOK P s.blocks := by
  unfold toStraightF at e
  dsimp only at e
  obtain ⟨start, hg, e⟩ := Option.bind_eq_some_iff.1 e
  have hbs : BlocksOK P (HoonMap.put (HoonMap.del blocks o) 0 start) := (h.del o).put (h o start hg)
  obtain ⟨⟨input, st⟩, hi, e⟩ := Option.bind_eq_some_iff.1 e
  obtain ⟨nargs, hn, e⟩ := Option.bind_eq_some_iff.1 e
  split at e
  · obtain ⟨new, hr, e⟩ := Option.map_eq_some_iff.1 e
    cases e; exact renameBlocks_rets _ hbs hr
  · obtain ⟨new, hr, e⟩ := Option.map_eq_some_iff.1 e
    cases e
    exact mapBlocks_rets hbs _ hr

/-! ## `+soft-done` -/

theorem ok_softDoneL : Ok.ok P (@Comp.softDoneL Map) := by
  intro E hE l
  induction l with
  | nil => intro _; unfold Comp.softDoneL; rw_run
  | cons x l ih => intro hl; unfold Comp.softDoneL; rw_run

/-- A block that is there is a block of the map. -/
theorem ok_blobAt : Ok.ok P (@Comp.blobAt Map _) := fun o _ => ⟨fun g a g' e hi => by
  unfold blobAt at e
  obtain ⟨b, hg, e⟩ := Option.map_eq_some_iff.1 e
  cases e; exact ⟨hi, hi o _ hg⟩⟩

theorem ok_softWalkM : Ok.ok P (@Comp.softWalkM Map _) := by
  intro src hsrc ned hned
  induction ned generalizing src with
  | _ => (repeat intro _); unfold Comp.softWalkM; (try dsimp only); rw_run

theorem ok_softWalksM : Ok.ok P (@Comp.softWalksM Map _) := by rw_def Comp.softWalksM

/-- The `%mean` branch of `+soft-emit`: the block of the fail path. -/
theorem ok_softEmitMean {aux : Option Noun} {out : Nat} {flag : Nat → CM Map Nat}
    (hf : Ok.ok P flag) {wal : List SoftWalk} {kon : List Pole} (hk : Ok.ok P kon) {rub : Nat} :
    Keeps P (InvG P) (Comp.softEmitMean aux out flag wal kon rub) := by
  unfold Comp.softEmitMean
  rw_run

theorem ok_softTry : Ok.ok P (@Comp.softTry Map _) := by rw_def Comp.softTry

theorem ok_softFlagLoop : Ok.ok P (@Comp.softFlagLoop Map _) := by
  intro f0 _ tops
  induction tops with
  | nil => (repeat intro _); unfold Comp.softFlagLoop; rw_run
  | cons x tops ih =>
    intro _ fla _ nxt _
    cases fla <;> unfold Comp.softFlagLoop <;> rw_run

theorem ok_reN : Ok.ok P (@Comp.reN Map) := by
  intro n
  induction n <;> intro _ <;> unfold Comp.reN <;> rw_run

/-- The ops are put behind the body of the head, so they may hold a call with its `%rtl` ops. -/
theorem ok_softFlag {s : SoftCall} {ops : List Pole} (h : bodyOK P ops) {tries : List (Nat × Nat × Need)} {ht lt : Jmp}
    {fail : Nat} : Keeps P (InvG P) (Comp.softFlag s ops tries ht lt fail : CM Map Nat) := by
  unfold Comp.softFlag
  rw_run

/-- The local step `go` of the cell branches is opened (`zetaDelta`), then walked. -/
theorem ok_softCutM : Ok.ok P (@Comp.softCutM Map) := by
  intro sur _ k _ org _ src _ ned
  induction ned generalizing src with
  | _ => (repeat intro _); unfold Comp.softCutM; (try dsimp only); rw_run <;> (dsimp +zetaDelta only; rw_run)

theorem ok_softCutsM : Ok.ok P (@Comp.softCutsM Map _) := by
  intro axs haxs sur hsur k hk l hl
  induction l with
  | _ => (repeat intro _); unfold Comp.softCutsM; (try dsimp only); rw_run

/-- The moves of the parts the callee takes whole: `%mov` only. -/
@[rw_simp] theorem ok_softMoves (tops : List (Nat × Nat × Need)) : Ok.ok P (softMoves tops) = True :=
  eq_true (fun p hp => by
    unfold softMoves at hp
    obtain ⟨⟨q, r, ned⟩, -, hx⟩ := List.mem_filterMap.1 hp
    cases ned <;> (try dsimp only at hx) <;>
      first | (cases hx; done) | (split at hx <;> first | (cases hx; done) | (cases hx; rfl)))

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

/-- The registers behind the first, of a list with the registers of a shape. -/
theorem restLen {v rest : List Nat} {r : Nat} {ret : Rets} (e : v = r :: rest) (h : v.length = ret.size) :
    rest.length + 1 = ret.size := by rw [← h, e]; rfl

/-- **`+soft-emit`** of an entry that holds the shape of its callee.  The block `plain` is the call with the `%rtl` ops
of that shape; every other block holds plain ops, or a body that was there with plain ops behind it. -/
theorem keeps_softEmit [HoonMapKeys Map] {mine : Rets} (hm : mine = P.s) {o : Nat} {s : SoftCall}
    (hs : softOK P s) : Keeps P (InvG P) (Comp.softEmit mine o s : CM Map Unit) := by
  unfold Comp.softEmit
  rw_run
  · -- `plain` with a memo key: `%cam`, and the shape is `~`
    have hk := hs ‹s.kin = 0›
    rw [‹s.key = some _›] at hk
    exact (bodyOK_cons (p := Pole.cam s.b [] 0 (A 0)) rfl).mp (camBody P (b := s.b) (subV := []) (r0 := 0) (k := A 0) hk
      (restLen ‹_› ‹_›))
  · -- `plain` with no memo key: the shape of the entry is the callee's
    have hk := hs ‹s.kin = 0›
    rw [‹s.key = Option.none›] at hk
    exact callBody P (key := Option.none) hk (restLen ‹_› ‹_›)

theorem ok_softEmit [HoonMapKeys Map] {mine : Rets} (hm : mine = P.s) :
    Ok.ok P (@Comp.softEmit Map _ _ mine) := fun _ _ _ hs => keeps_softEmit hm hs

/-- **`+soft-done` keeps the clause**: `+soft-emit` of every entry of `soft.gen`, which hold the shapes of their callees. -/
theorem softDone_rets [HoonMapKeys Map] {mine : Rets} (hm : mine = P.s)
    {tapS : Map SoftCall → List (Nat × SoftCall)}
    (htap : ∀ m o c, (o, c) ∈ tapS m → HoonMap.get m o = some c) {st : GenSf Map} {g : Gen Map}
    (hi : InvS P st) (e : softDone (softEmit mine) tapS st = some g) : BlocksOK P g.blocks := by
  unfold softDone at e
  split at e
  · cases e; exact hi.1
  · obtain ⟨⟨u, g'⟩, h, e⟩ := Option.map_eq_some_iff.1 e
    cases e
    exact ((ok_softDoneL (softEmit mine) (ok_softEmit hm) (tapS st.soft)
      (fun x hx => ⟨trivial, hi.2 x.1 x.2 (htap _ _ _ hx)⟩)).keep st.g u g' h hi.1).1

/-! ## `+coerce-lazy` -/

theorem ok_sureNoneS : Ok.ok P (@Comp.sureNoneS Map _) := by rw_def Comp.sureNoneS

theorem ok_sureLoopS : Ok.ok P (@Comp.sureLoopS Map _) := by
  intro o ho blk hblk sof hsof up hup x hx ned hned
  induction ned generalizing up x with
  | _ => (repeat intro _); unfold Comp.sureLoopS; (try dsimp only); rw_run

/-- `+lax-open` on one path: the ops in front are those of `laxPartsOps`. -/
theorem laxOpenPath_ok (n t : Need) (axe : Nat) (lop : List Pole) (h : Ok.ok P lop) :
    Ok.ok P (laxOpenPath n t axe lop).2 := by
  induction n generalizing t axe lop with
  | pair p q ihp ihq =>
    cases t with
    | lax g r h' t' =>
      have h2 : Ok.ok P (laxPartsOps g r ++ lop) := (ok_append _ _).2 ⟨of_eq_true (ok_laxPartsOps _ _), h⟩
      unfold laxOpenPath
      split
      · exact h
      · split
        · exact ihp _ _ _ h2
        · exact ihq _ _ _ h2
    | pair tp tq =>
      unfold laxOpenPath
      split
      · exact h
      · split
        · exact ihp _ _ _ h
        · exact ihq _ _ _ h
    | _ => unfold laxOpenPath; exact h
  | _ => cases t <;> (unfold laxOpenPath; exact h)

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

theorem ok_wholePre : Ok.ok P (@Comp.wholePre Map) := by
  intro ned
  induction ned with
  | pair p q ihp ihq =>
    intro _ tar _ kon hkon
    cases tar <;> unfold Comp.wholePre <;> dsimp only <;> rw_run
  | _ => (repeat intro _); unfold Comp.wholePre; rw_run

theorem ok_coerceKon : Ok.ok P (@Comp.coerceKon Map _) := by rw_def Comp.coerceKon

theorem ok_coerceLazyS : Ok.ok P (@Comp.coerceLazyS S _ Map _) := by
  rw_def Comp.coerceLazyS
  all_goals exact laxOpen_eq (by assumption)

theorem ok_konAdd : Ok.ok P (@Comp.konAdd Map _) := by rw_def Comp.konAdd

theorem ok_coerceEntS : Ok.ok P (@Comp.coerceEntS S _ Map _) := by rw_def Comp.coerceEntS

theorem ok_coerceLazyLS : Ok.ok P (@Comp.coerceLazyLS S _ Map _) := by rw_def Comp.coerceLazyLS

/-! ## `finish` of `member`, and `+compile-unary` -/

/-- `+collapse-shape`: a raw step, the registers by `needOrdAllocRegs`. -/
theorem ok_collapseShapeS : Ok.ok P (@Comp.collapseShapeS S _ Map) := fun nex _ less _ fre _ => ⟨fun g a g' e hi => by
  unfold collapseShapeS at e
  split at e
  · exact nomatch e
  · obtain ⟨ord, -, e⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨⟨nedF, g1⟩, h, e⟩ := Option.map_eq_some_iff.1 e
    cases e
    exact ⟨((ok_needOrdAllocRegs ord trivial).keep g _ _ h hi).1, OkTriv.triv _ _⟩⟩

/-- The end of `finish`: `+to-straight`, behind `+coerce-soft` at a pessimized need. -/
theorem finPes_rets [HoonMapKeys Map] (ring : Bell → Option Ring) {mine : Rets} (hm : mine = P.s)
    {pes : Option (Bell × NeedOrd)} (ned : Need) (o : Nat) {g : Gen Map} {s : Straight Map}
    (h : BlocksOK P g.blocks) (e : finPes ring mine pes ned o g = some s) : BlocksOK P s.blocks := by
  unfold finPes at e
  split at e
  · exact toStraightF_rets h e
  · rename_i b np
    obtain ⟨⟨⟨nd, first⟩, g'⟩, hc, e⟩ := Option.bind_eq_some_iff.1 e
    exact toStraightF_rets ((ok_coerceSoftM hm).keep g _ g' hc h).1 e

/-- **`finish` of `member`.** -/
theorem finishS_rets [HoonMapKeys Map] (ring : Bell → Option Ring) {mine : Rets} (hm : mine = P.s)
    {tapS : Map SoftCall → List (Nat × SoftCall)}
    (htap : ∀ m o c, (o, c) ∈ tapS m → HoonMap.get m o = some c) {b : Bell} (cape : Cape)
    (r : MemRes S) (pes : Option NeedOrd) {st : GenSf Map} {s : Straight Map} (hi : InvS P st)
    (e : finishS ring mine tapS b cape r pes st = some s) : BlocksOK P s.blocks := by
  unfold finishS at e
  obtain ⟨⟨u, g3⟩, h1, e⟩ := Option.bind_eq_some_iff.1 e
  obtain ⟨g3', h2, e⟩ := Option.bind_eq_some_iff.1 e
  obtain ⟨⟨u', g4⟩, h3, e⟩ := Option.bind_eq_some_iff.1 e
  have i3 := ((ok_coerceLazyLS r.nedFinal trivial cape trivial r.o trivial r.laz (OkTriv.triv _ _)).keep st _ g3 h1 hi).1
  have i3' := softDone_rets hm htap i3 h2
  have i4 := ((ok_addOps r.o trivial (r.bak.2.map fun (reg, v) => Pole.imm v reg)
    (fun p hp => by obtain ⟨x, -, rfl⟩ := List.mem_map.1 hp; rfl)).keep g3' _ g4 h3 i3').1
  exact finPes_rets ring hm _ _ i4 e

/-- The table that `+callee-rets` reads, and the shape of the function. -/
def parOf (mono : Bool) (env : CallEnv) : Par := ⟨fun b => (env.rets b).getD Rets.one, retsMine mono env⟩

theorem envR_parOf (mono : Bool) (env : CallEnv) : EnvR (parOf mono env) env := fun b r h => by
  show (env.rets b).getD Rets.one = r
  rw [h]; rfl

/-- The run of `member`: from the empty state, the walk and `+collapse-shape`. -/
theorem memberRes_rets {env : CallEnv} {snd : Nomm → NeedOrd → Bool} {nm : Nomm} {less : Sock} {hel fre : Cape}
    {r : MemRes LS} {st : GenSf TM} (e : memberRes env snd nm less hel fre = some (r, st)) :
    InvS (parOf false env) st := by
  unfold memberRes at e
  split at e
  · cases e
  · obtain ⟨⟨nex, g1⟩, h1, e⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨⟨⟨nedF, laz, o⟩, g2⟩, h2, e⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨bak, h3, e⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨sur, h4, e⟩ := Option.map_eq_some_iff.1 e
    cases e
    have i1 := ((ok_runModel (envR_parOf false env) rfl nm CGoalL.done []).keep _ nex g1 h1
      ⟨BlocksOK.empty _, SoftsOK.empty _⟩).1
    exact ⟨((ok_collapseShapeS nex (OkTriv.triv _ _) _ trivial _ trivial).keep g1.g _ g2 h2 i1.1).1, i1.2⟩

/-- **`member` at `%done`**: the straight is well formed as to products in parts, at the table that `+callee-rets`
reads and at the shape `mine.gen`. -/
theorem memberDone_rets {env : CallEnv} {snd : Nomm → NeedOrd → Bool} {b : Bell} {nm : Nomm} {hel fre : Cape}
    {keep : Bool} {was prev : Option NeedOrd} {topB : NeedOrd} {out : MemOut TM}
    (e : memberDone env snd b nm hel fre keep was prev topB = some out) :
    RetsWf (fun b => (env.rets b).getD Rets.one) env.mine out.str.blocks := by
  refine BlocksOK.wf (P := parOf false env) ?_
  unfold memberDone at e
  split at e
  · cases e
  · obtain ⟨⟨r, st⟩, h1, e⟩ := Option.bind_eq_some_iff.1 e
    have hi := memberRes_rets h1
    dsimp only at e
    split at e
    · obtain ⟨s, h2, e⟩ := Option.map_eq_some_iff.1 e
      cases e
      exact finishS_rets env.ring rfl (fun m o c h => (TreapMap.mem_tap m o c).1 h) _ r _ hi h2
    · obtain ⟨np, h2, e⟩ := Option.bind_eq_some_iff.1 e
      obtain ⟨s, h3, e⟩ := Option.map_eq_some_iff.1 e
      cases e
      exact finishS_rets env.ring rfl (fun m o c h => (TreapMap.mem_tap m o c).1 h) _ r _ hi h3

/-- **`+compile-unary`**, in its text (`unaryDone`, `unaryText`): the function returns one noun. -/
theorem unary_rets {env : CallEnv} {snd : Nomm → NeedOrd → Bool} {nm : Nomm} {s : Straight TM}
    (e : ((runModel true env snd nm CGoalL.done [] (GenSf.ofGen gen0)).bind fun (nex, s1) =>
      (kerfS nex s1).bind fun ((o, sub), s2) => toStraightF s2.g.cond s2.g.blocks (Need.this sub) o) = some s) :
    RetsWf (fun b => (env.rets b).getD Rets.one) Rets.one s.blocks := by
  refine BlocksOK.wf (P := parOf true env) ?_
  obtain ⟨⟨nex, s1⟩, h1, e⟩ := Option.bind_eq_some_iff.1 e
  obtain ⟨⟨⟨o, sub⟩, s2⟩, h2, e⟩ := Option.bind_eq_some_iff.1 e
  have i1 := ((ok_runModel (envR_parOf true env) rfl nm CGoalL.done []).keep _ nex s1 h1
    ⟨BlocksOK.empty _, SoftsOK.empty _⟩).1
  exact toStraightF_rets ((ok_kerfS nex (OkTriv.triv _ _)).keep s1 _ s2 h2 i1).1.1 e

end Formalization.SkaModel.RW
