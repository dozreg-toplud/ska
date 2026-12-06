import lemmas.Ska.RunTotalFin

/-!
# `+soft-done` keeps the graphs of the finish (track W16)

`SoftDoneFin` (`RunTotalFin.lean`, track W15) asks of `+soft-done` (`softDone softEmit`) that it
answers, that the register counter grows, and that it keeps the block graph `BG`, the complete graph
`GX` and that no block leads to the entry `o` (`NoInto`).  Here everything but the answer is a
theorem: **`softDoneFin_of`** (any `tapS` listing the entries of the map once) and, at the state of
the `%done` finish, **`softDoneFin_fin`**.

* `GI o g`: `%run` mode, every made label has a block (`Full`), and every block ends in no `%lti`
  and in a `%bom` with a target only at a made label that is not `o`.  `GM o m`: every answer of
  `m` raises `re` and keeps `GI o` (`gm_softEmit`: every block `+soft-emit` writes ends in a `%hop`,
  a `%brz`, a `%clq` or a call, or is a copy of the epilogue, a `%hop` by its assert).
* `noInto_softEmit`: `+soft-emit` adds no jump into an old label no block leads to: the rank of
  the batch (`Raw.bst_softEmit`) is taken with that label above every other label, and the `cap`s
  are bounded by the ranks of the entry's labels.
* `bg_gx_of`: `RG` (`Raw.rg_softDoneL`) and `GI` give `BG` and `GX` (the chains of passed blocks
  end by the rank, `chainsEnd_of_rk`).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Formalization
namespace SkaModel
namespace Comp

open Nock Lazy Raw

variable {Map : Type → Type} [HoonMap Map] [HoonMapKeys Map]

/-! ## The ends `+soft-emit` writes -/

/-- An end with no `%lti` and no `%bom` with a target. -/
def FinLit (f : Termin) : Prop := isLti f = false ∧ ∀ x, f ≠ Termin.bom (some x)

theorem finLit_hop (t : Jmp) : FinLit (Termin.hop t) := ⟨rfl, fun _ h => Termin.noConfusion h⟩

theorem finLit_brz (r : Nat) (z o : Jmp) : FinLit (Termin.brz r z o) := ⟨rfl, fun _ h => Termin.noConfusion h⟩

theorem finLit_clq (r : Nat) (z o : Jmp) : FinLit (Termin.clq r z o) := ⟨rfl, fun _ h => Termin.noConfusion h⟩

theorem finLit_jumpOpR (b : Bell) (rin : Option Noun) (pes : Option Nat) (v : List Nat) :
    FinLit (jumpOpR b rin pes v) := by
  unfold jumpOpR
  split <;> exact ⟨rfl, fun _ h => Termin.noConfusion h⟩

theorem finLit_of_hopJmp {f : Termin} (h : hopJmp f ≠ Option.none) : FinLit f := by
  cases f with
  | hop t => exact finLit_hop t
  | _ => exact absurd rfl h

/-! ## The graph facts and the steps that keep them -/

/-- **The graph facts `+soft-done` keeps** at the entry `o`: `%run` mode, every made label has a
block, every block ends in no `%lti`, and in a `%bom` with a target only at a made label not `o`. -/
structure GI (o : Nat) (g : Gen Map) : Prop where
  drop : g.drop = false
  full : Full g
  fin : ∀ k b, HoonMap.get g.blocks k = some b → isLti b.fin = false ∧
    ∀ x, b.fin = Termin.bom (some x) → 1 ≤ x ∧ x < g.bo ∧ x ≠ o

/-- Every answer of `m` raises `re` and keeps `GI o`.  A structure, so that `intro` does not open it. -/
structure GM (o : Nat) {α : Type} (m : CM Map α) : Prop where
  re : ∀ g x g', m g = some (x, g') → g.re ≤ g'.re
  gi : ∀ g x g', m g = some (x, g') → GI o g → GI o g'

/-- Every answer of `m` changes only `re`, up. -/
structure ORM {α : Type} (m : CM Map α) : Prop where
  q : ∀ g x g', m g = some (x, g') → OnlyRe g g'

namespace ORM

theorem pure' {α : Type} (a : α) : ORM (pure a : CM Map α) :=
  ⟨fun g x g' h => by cases h; exact OnlyRe.refl g⟩

theorem bind' {α β : Type} {m : CM Map α} {f : α → CM Map β} (hm : ORM m) (hf : ∀ a, ORM (f a)) :
    ORM (m >>= f) :=
  ⟨fun g x g' h => by
    obtain ⟨a, g1, h1, h2⟩ := bind_some h
    exact (hm.q _ _ _ h1).trans ((hf a).q _ _ _ h2)⟩

theorem crash {α : Type} : ORM (crashM : CM Map α) := ⟨fun _ _ _ h => by cases h⟩

theorem re' : ORM (re : CM Map Nat) := ⟨fun g x g' h => by cases h; exact OnlyRe.succ g⟩

theorem get' : ORM (get : CM Map (Gen Map)) := ⟨fun g x g' h => by cases h; exact OnlyRe.refl g⟩

theorem ite' {α : Type} (c : Prop) [Decidable c] {m1 m2 : CM Map α} (h1 : c → ORM m1) (h2 : ¬ c → ORM m2) :
    ORM (if c then m1 else m2) := by
  by_cases hc : c
  · rw [if_pos hc]; exact h1 hc
  · rw [if_neg hc]; exact h2 hc

end ORM

theorem orm_needOrd (ord : NeedOrd) : ORM (needOrdAllocRegs ord : CM Map Need) :=
  ⟨fun g x g' e => (needOrdAllocRegs_ge ord g x g' e).1⟩

theorem orm_hopOf (o : Nat) (bd : Bool) : ORM (hopOf o bd : CM Map (Blob × Jmp)) :=
  ⟨fun g x g' e => by rw [(hopOf_eq (b := x.1) (t := x.2) e).1]; exact OnlyRe.refl g⟩

theorem orm_blobAt (o : Nat) : ORM (blobAt o : CM Map Blob) :=
  ⟨fun g x g' e => by rw [(blobAt_eq e).1]; exact OnlyRe.refl g⟩

theorem orm_reN : ∀ n : Nat, ORM (reN n : CM Map (List Nat))
  | 0 => by unfold reN; exact ORM.pure' _
  | n + 1 => by unfold reN; exact ORM.bind' ORM.re' fun _ => ORM.bind' (orm_reN n) fun _ => ORM.pure' _

/-- **`+soft-cut` changes only `re`** (as `qm_softCutM`). -/
theorem orm_softCutM (axs : List (Nat × Nat)) (sur : NeedOrd) (k : Sock) :
    ∀ (src : Nat) (ned : Need), ORM (softCutM axs sur k src ned : CM Map (List Pole × List (Nat × Nat × Need)))
  | _, Need.none => by unfold softCutM; exact ORM.pure' _
  | src, Need.this r => by
    unfold softCutM
    split
    · exact ORM.pure' _
    · exact ORM.ite' _ (fun _ => ORM.crash) fun _ => ORM.pure' _
  | src, Need.pair h t => by
    have go : ORM ((do
        let rh ← re
        let rt ← re
        let (oh, th) ← softCutM axs sur k rh h
        let (ot, tt) ← softCutM axs sur k rt t
        pure (Pole.cel src :: (softSide (Pole.hed src rh) oh th ++ softSide (Pole.tal src rt) ot tt), th ++ tt)) :
          CM Map (List Pole × List (Nat × Nat × Need))) :=
      ORM.bind' ORM.re' fun rh => ORM.bind' ORM.re' fun rt => ORM.bind' (orm_softCutM axs sur k rh h) fun _ =>
        ORM.bind' (orm_softCutM axs sur k rt t) fun _ => ORM.pure' _
    unfold softCutM
    split
    · exact ORM.pure' _
    · split
      · exact ORM.crash
      · exact ORM.pure' _
      · exact go
    · exact go
  | src, Need.both r h t => by
    have go : ORM ((if src = r then crashM else do
        let rh ← re
        let rt ← re
        let (oh, th) ← softCutM axs sur k rh h
        let (ot, tt) ← softCutM axs sur k rt t
        pure (Pole.mov src r :: Pole.cel src ::
          (softSide (Pole.hed src rh) oh th ++ softSide (Pole.tal src rt) ot tt), th ++ tt)) :
          CM Map (List Pole × List (Nat × Nat × Need))) :=
      ORM.ite' _ (fun _ => ORM.crash) fun _ => ORM.bind' ORM.re' fun rh => ORM.bind' ORM.re' fun rt =>
        ORM.bind' (orm_softCutM axs sur k rh h) fun _ => ORM.bind' (orm_softCutM axs sur k rt t) fun _ => ORM.pure' _
    unfold softCutM
    rcases hs : softAxis axs (Need.both r h t) with _ | _ | q
    · simp only [hs]; exact ORM.pure' _
    · simp only [hs]; exact go
    · rcases hq : sureAt q sur k with _ | _ | _
      · simp only [hs, hq]; exact ORM.crash
      · simp only [hs, hq]; exact ORM.pure' _
      · simp only [hs, hq]; exact go

theorem orm_softCutsM (axs : List (Nat × Nat)) (sur : NeedOrd) (k : Sock) :
    ∀ (req : List (Nat × Need)) (acc : List Pole × List (Nat × Nat × Need)),
      ORM (softCutsM axs sur k req acc : CM Map (List Pole × List (Nat × Nat × Need)))
  | [], _ => by unfold softCutsM; exact ORM.pure' _
  | (src, ned) :: rest, acc => by
    unfold softCutsM
    exact ORM.bind' (orm_softCutM axs sur k src ned) fun _ => orm_softCutsM axs sur k rest _

/-- **`+soft-cons` changes only `re`** (as `qm_softConsM`, at every sock). -/
theorem orm_softConsM (tom : List (Nat × Nat)) :
    ∀ (ned : Need) (axe : Nat) (k : Sock), ORM (softConsM tom ned axe k : CM Map (List Pole × Nat))
  | ned, axe, k => by
    unfold softConsM
    split
    · exact ORM.pure' _
    · split
      · exact ORM.pure' _
      · exact ORM.pure' _
      · exact ORM.bind' ORM.re' fun r => by split <;> first | exact ORM.pure' _ | exact ORM.crash
      · exact ORM.bind' (orm_softConsM tom _ _ _) fun _ => ORM.bind' (orm_softConsM tom _ _ _) fun _ =>
          ORM.bind' ORM.re' fun _ => ORM.pure' _

namespace GM

variable {o : Nat}

theorem pure' {α : Type} (a : α) : GM o (pure a : CM Map α) :=
  ⟨fun g x g' h => by cases h; exact Nat.le_refl _, fun g x g' h G => by cases h; exact G⟩

theorem bind' {α β : Type} {m : CM Map α} {f : α → CM Map β} (hm : GM o m) (hf : ∀ a, GM o (f a)) :
    GM o (m >>= f) :=
  ⟨fun g x g' h => by
    obtain ⟨a, g1, h1, h2⟩ := bind_some h
    exact Nat.le_trans (hm.re _ _ _ h1) ((hf a).re _ _ _ h2),
   fun g x g' h G => by
    obtain ⟨a, g1, h1, h2⟩ := bind_some h
    exact (hf a).gi _ _ _ h2 (hm.gi _ _ _ h1 G)⟩

/-- `bind'` where the continuation is asked only at the answers of `m` with `Q`. -/
theorem bindR {α β : Type} {m : CM Map α} {f : α → CM Map β} {Q : α → Prop} (hm : GM o m)
    (hq : ∀ g x g', m g = some (x, g') → Q x) (hf : ∀ a, Q a → GM o (f a)) : GM o (m >>= f) :=
  ⟨fun g x g' h => by
    obtain ⟨a, g1, h1, h2⟩ := bind_some h
    exact Nat.le_trans (hm.re _ _ _ h1) ((hf a (hq _ _ _ h1)).re _ _ _ h2),
   fun g x g' h G => by
    obtain ⟨a, g1, h1, h2⟩ := bind_some h
    exact (hf a (hq _ _ _ h1)).gi _ _ _ h2 (hm.gi _ _ _ h1 G)⟩

theorem crash {α : Type} : GM o (crashM : CM Map α) := ⟨fun _ _ _ h => (by cases h), fun _ _ _ h _ => (by cases h)⟩

theorem ite' {α : Type} (c : Prop) [Decidable c] {m1 m2 : CM Map α} (h1 : c → GM o m1) (h2 : ¬ c → GM o m2) :
    GM o (if c then m1 else m2) := by
  by_cases hc : c
  · rw [if_pos hc]; exact h1 hc
  · rw [if_neg hc]; exact h2 hc

theorem ofORM {α : Type} {m : CM Map α} (h : ORM m) : GM o m :=
  ⟨fun g x g' e => (h.q _ _ _ e).le, fun g x g' e G => by
    obtain ⟨k, rfl, -⟩ := h.q _ _ _ e
    exact ⟨G.drop, G.full, G.fin⟩⟩

theorem emit' {b : Blob} (hf : FinLit b.fin) : GM o (Comp.emit b : CM Map Nat) :=
  ⟨fun g x g' e => by obtain ⟨-, rfl⟩ := emit_lab e; exact Nat.le_refl _, fun g x g' e G => by
    obtain ⟨-, rfl⟩ := emit_lab e
    have eg : ∀ k, HoonMap.get (g.emitted b).blocks k = if k = g.bo then some b else HoonMap.get g.blocks k :=
      fun k => by simp only [Gen.emitted, G.drop, Bool.false_eq_true, if_false, HoonMap.get_put]
    refine ⟨by simp only [Gen.emitted]; exact G.drop, fun x h1 h2 => ?_, fun k b' hk => ?_⟩
    · unfold HasB; rw [eg]
      split
      · rfl
      · simp only [Gen.emitted] at h2
        exact G.full x h1 (by omega)
    · rw [eg] at hk
      split at hk
      · cases hk
        exact ⟨hf.1, fun x hx => absurd hx (hf.2 x)⟩
      · obtain ⟨l, r⟩ := G.fin k b' hk
        exact ⟨l, fun x hx => by
          obtain ⟨a1, a2, a3⟩ := r x hx
          exact ⟨a1, by simp only [Gen.emitted]; omega, a3⟩⟩⟩

theorem emir' {a : Nat} {b : Blob} (hf : FinLit b.fin) : GM o (Comp.emir a b : CM Map Unit) :=
  ⟨fun g x g' e => by
    simp only [Comp.emir, Option.some.injEq, Prod.mk.injEq] at e
    obtain ⟨-, rfl⟩ := e
    split <;> exact Nat.le_refl _,
   fun g x g' e G => by
    simp only [Comp.emir, G.drop, Bool.false_eq_true, if_false, Option.some.injEq, Prod.mk.injEq] at e
    obtain ⟨-, rfl⟩ := e
    refine ⟨rfl, fun x h1 h2 => ?_, fun k b' hk => ?_⟩
    · unfold HasB; simp only [HoonMap.get_put]
      split
      · rfl
      · exact G.full x h1 h2
    · simp only [HoonMap.get_put] at hk
      split at hk
      · cases hk
        exact ⟨hf.1, fun x hx => absurd hx (hf.2 x)⟩
      · exact G.fin k b' hk⟩

end GM

/-! ## `+soft-emit` keeps the graph facts -/

variable {o : Nat}

theorem gm_monoTryLoop (fail : Nat) : ∀ (ned : Need) (r x : Nat), GM o (monoTryLoop fail ned r x : CM Map Nat)
  | Need.none, _, _ => by unfold monoTryLoop; exact GM.pure' _
  | Need.this rn, r, x => by
    unfold monoTryLoop
    exact GM.ite' _ (fun _ => GM.crash) fun _ => GM.emit' (finLit_hop _)
  | Need.pair h t, r, x => by
    unfold monoTryLoop
    exact GM.bind' (GM.ofORM ORM.re') fun _ => GM.bind' (GM.ofORM ORM.re') fun _ =>
      GM.bind' (gm_monoTryLoop fail t _ _) fun _ => GM.bind' (gm_monoTryLoop fail h _ _) fun _ =>
      GM.bind' (GM.emit' (finLit_hop _)) fun _ => GM.emit' (finLit_clq _ _ _)
  | Need.both rn h t, r, x => by
    unfold monoTryLoop
    exact GM.bind' (GM.ofORM ORM.re') fun _ => GM.bind' (GM.ofORM ORM.re') fun _ =>
      GM.bind' (gm_monoTryLoop fail t _ _) fun _ => GM.bind' (gm_monoTryLoop fail h _ _) fun _ =>
      GM.ite' _ (fun _ => GM.crash) fun _ => GM.bind' (GM.emit' (finLit_hop _)) fun _ => GM.emit' (finLit_clq _ _ _)

theorem gm_softTry (src : Nat) (ned : Need) (pre f nxt : Nat) : GM o (softTry src ned pre f nxt : CM Map Nat) := by
  unfold softTry
  exact GM.bind' (GM.emit' (finLit_hop _)) fun _ => GM.bind' (GM.ofORM (orm_needOrd _)) fun _ =>
    GM.bind' (GM.emit' (finLit_hop _)) fun _ => GM.bind' (GM.ofORM ORM.re') fun _ =>
    GM.bind' (GM.ofORM ORM.re') fun _ => GM.bind' (GM.emit' (finLit_hop _)) fun _ => gm_monoTryLoop _ _ _ _

theorem gm_softFlagLoop (f0 : Nat) :
    ∀ (tops : List (Nat × Nat × Need)) (fla : List Nat) (nxt : Nat),
      GM o (softFlagLoop f0 tops fla nxt : CM Map (Nat × Nat))
  | [], _, _ => by unfold softFlagLoop; exact GM.pure' _
  | (_, r, ned) :: tops, fl :: fla, nxt => by
    unfold softFlagLoop
    exact GM.bind' (gm_softTry _ _ _ _ _) fun n => GM.bind' (gm_softFlagLoop f0 tops fla n) fun _ => GM.pure' _
  | _ :: _, [], _ => by unfold softFlagLoop; exact GM.crash

theorem gm_softFlag (s : SoftCall) (ops : List Pole) (tries : List (Nat × Nat × Need)) (ht lt : Jmp) (fail : Nat) :
    GM o (softFlag s ops tries ht lt fail : CM Map Nat) := by
  unfold softFlag
  exact GM.bind' (GM.ofORM ORM.re') fun _ => GM.bind' (GM.ofORM (orm_reN _)) fun _ =>
    GM.bind' (gm_softFlagLoop _ _ _ _) fun _ => GM.bind' (GM.emir' (finLit_hop _)) fun _ =>
    GM.bind' (GM.emir' (finLit_brz _ _ _)) fun _ => GM.pure' _

theorem gm_tryFold (F : Nat → Nat × Nat × Need → CM Map Nat) (hF : ∀ nxt p, GM o (F nxt p)) :
    ∀ (tries : List (Nat × Nat × Need)) (nxt : Nat), GM o (tries.foldlM F nxt : CM Map Nat)
  | [], nxt => by rw [List.foldlM_nil]; exact GM.pure' _
  | p :: rest, nxt => by
    rw [List.foldlM_cons]; exact GM.bind' (hF _ _) fun y => gm_tryFold F hF rest y

theorem gm_softEmitMean (aux : Option (Nat × Noun)) (out plain : Nat) (flag : Nat → CM Map Nat)
    (hflag : ∀ f, GM o (flag f)) (kon : List Pole) (rub : Nat) :
    GM o (softEmitMean aux out plain flag kon rub : CM Map Unit) := by
  unfold softEmitMean
  split
  · exact GM.crash
  · exact GM.bind' (GM.ofORM ORM.re') fun _ => GM.bind' (GM.emit' (finLit_hop _)) fun _ =>
      GM.bind' (GM.emit' (finLit_hop _)) fun _ => GM.bind' (GM.ofORM (orm_blobAt _)) fun _ =>
      GM.ite' _ (fun _ => GM.crash) fun _ => GM.bind' (GM.emir' (finLit_hop _)) fun _ =>
      GM.bind' (hflag _) fun _ => GM.bind' (GM.ofORM (orm_blobAt _)) fun epi =>
      GM.ite' _ (fun _ => GM.crash) fun hc =>
        have hf : FinLit epi.fin := finLit_of_hopJmp fun h => hc (Or.inr h)
        GM.bind' (GM.emit' hf) fun _ => GM.bind' (GM.emit' hf) fun _ => GM.emir' (finLit_brz _ _ _)

/-- **`+soft-emit` raises `re` and keeps the graph facts.** -/
theorem gm_softEmit (x : Nat) (s : SoftCall) : GM o (softEmit x s : CM Map Unit) := by
  unfold softEmit
  split
  · exact GM.pure' _
  · refine GM.bind' (GM.ofORM (orm_softCutsM _ _ _ _ _)) fun cut => ?_
    refine GM.bindR (Q := fun p : Blob × Jmp => p.1.fin = Termin.hop p.2) (GM.ofORM (orm_hopOf _ _))
      (fun g p g' e => (hopOf_eq (b := p.1) (t := p.2) e).2.2.2.1) fun hh hq => ?_
    have hf : FinLit hh.1.fin := by rw [hq]; exact finLit_hop _
    refine GM.ite' _ (fun _ => GM.emir' hf) fun _ => ?_
    refine GM.bind' (GM.ofORM (orm_hopOf _ _)) fun _ => ?_
    refine GM.bind' (GM.ofORM (orm_softConsM _ _ _ _)) fun _ => ?_
    refine GM.ite' _ (fun _ => gm_softEmitMean _ _ _ _ (fun _ => gm_softFlag _ _ _ _ _ _) _ _) fun _ => ?_
    refine GM.bind' (GM.ite' _ (fun _ => GM.emit' (finLit_jumpOpR _ _ _ _)) fun _ =>
      GM.ite' _ (fun _ => GM.bind' (GM.ofORM ORM.re') fun _ => GM.bind' (GM.ofORM ORM.re') fun _ =>
        GM.bind' (GM.ofORM ORM.re') fun _ => GM.bind' (GM.emit' (finLit_hop _)) fun _ =>
        GM.bind' (GM.emir' (finLit_hop _)) fun _ => GM.emit' (finLit_hop _)) fun _ => GM.crash) fun _ => ?_
    refine GM.bind' (GM.emit' (finLit_hop _)) fun _ => ?_
    refine GM.bind' (GM.ofORM ORM.get') fun _ => ?_
    split
    · exact GM.crash
    · exact GM.bind' (gm_softFlag _ _ _ _ _ _) fun _ => GM.pure' _
    · exact GM.bind' (gm_tryFold _ (fun _ _ => gm_monoTryLoop _ _ _ _) _ _) fun _ =>
        GM.bind' (GM.emir' hf) fun _ => GM.emir' (finLit_hop _)

/-! ## No new jump into the entry -/

/-- The ranks below `n`, summed. -/
def rkSum (ρ : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => rkSum ρ n + ρ n

theorem le_rkSum (ρ : Nat → Nat) : ∀ {n y : Nat}, y < n → ρ y ≤ rkSum ρ n
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | n + 1, y, h => by
    unfold rkSum
    rcases Nat.lt_succ_iff_lt_or_eq.mp h with h | rfl
    · have := le_rkSum ρ h; omega
    · omega

/-- A rank with the label `x` raised to `M`. -/
def bumpRk (ρ : Nat → Nat) (x M : Nat) : Nat → Nat := fun y => if y = x then M else ρ y

theorem bumpRk_self (ρ : Nat → Nat) (x M : Nat) : bumpRk ρ x M x = M := by simp [bumpRk]

theorem bumpRk_ne (ρ : Nat → Nat) {x y : Nat} (M : Nat) (h : y ≠ x) : bumpRk ρ x M y = ρ y := by
  simp [bumpRk, h]

theorem finJumps_sub_finTs {f : Termin} {j : Jmp} (h : j ∈ finJumps f) : j ∈ finTs f := by
  cases f with
  | bom x => simp [finJumps] at h
  | _ => exact h

theorem finTs_cases {f : Termin} {j : Jmp} (h : j ∈ finTs f) :
    (∃ x, f = Termin.bom (some x) ∧ j = ⟨[], x⟩) ∨ j ∈ finJumps f := by
  cases f with
  | bom x =>
    cases x with
    | none => simp [finTs, finJumps] at h
    | some x => exact Or.inl ⟨x, rfl, by simpa [finTs] using h⟩
  | _ => exact Or.inr h

/-- **`+soft-emit` adds no jump into an old label `o` no block leads to** (its `%bom` ends aside,
`hb`): the batch rank (`Raw.bst_softEmit`) with `o` raised above every old label and the entry's
labels, so the jumps of the re-pointed and fresh blocks into old labels (below the rank of an entry's
label, or below a `cap`) miss `o`; the other old blocks are kept. -/
theorem noInto_softEmit {g g' : Gen Map} {x : Nat} {s : SoftCall} {u : Unit} (h : RG g) (E : SoftEnt g s)
    (e : (softEmit x s : CM Map Unit) g = some (u, g')) (ho : o < g.bo) (hn : NoInto g o)
    (hb : ∀ k b', HoonMap.get g'.blocks k = some b' → ∀ y, b'.fin = Termin.bom (some y) → y ≠ o) :
    NoInto g' o := by
  obtain ⟨ρ, hρ⟩ := h.rk.2.1
  have hρ' : DownRk (bumpRk ρ o (rkSum ρ g.bo + softRk ρ s + 1)) g.blocks := fun k b hk => by
    refine ⟨(hρ k b hk).1, fun j hj => ⟨((hρ k b hk).2 j hj).1, ?_⟩⟩
    have hjo : j.there ≠ o := hn k b hk j (finJumps_sub_finTs hj)
    have hr := ((hρ k b hk).2 j hj).2
    have hs := le_rkSum ρ (h.rk.2.2 k b hk j hj)
    rw [bumpRk_ne ρ _ hjo]
    by_cases hk : k = o
    · rw [hk, bumpRk_self]; omega
    · rw [bumpRk_ne ρ _ hk]; exact hr
  have hK : ∀ y, SoftLab s y → bumpRk ρ o (rkSum ρ g.bo + softRk ρ s + 1) y ≤ rkSum ρ g.bo + softRk ρ s + 1 :=
    fun y hy => by
      by_cases hyo : y = o
      · rw [hyo, bumpRk_self]; exact Nat.le_refl _
      · rw [bumpRk_ne ρ _ hyo]; have := softRk_le (ρ0 := ρ) hy; omega
  obtain ⟨cap, hc, B⟩ := bst_softEmit h E hρ' hK e
  intro k b' hk j hj
  by_cases hko : k < g.bo ∧ ¬ SoftLab s k
  · have S := B.old k hko.1 (fun hR => hko.2 hR.2)
    cases e0 : HoonMap.get g.blocks k with
    | none => rw [S.2 e0] at hk; cases hk
    | some b =>
      obtain ⟨b'', h'', -, f⟩ := S.1 b e0
      rw [hk] at h''; cases h''
      rw [f] at hj
      exact hn k b e0 j hj
  · rcases finTs_cases hj with ⟨y, hy, rfl⟩ | hj'
    · exact hb k b' hk y hy
    · intro heq
      by_cases hR : k < g.bo ∧ SoftLab s k
      · obtain ⟨-, J⟩ := B.rep k b' hR hk
        rcases (J j hj').2 with ⟨l, -⟩ | ⟨-, lt⟩
        · omega
        · rw [heq, bumpRk_self] at lt
          have := hK k hR.2
          omega
      · have hk' : g.bo ≤ k := by
          by_cases hlt : k < g.bo
          · exact absurd ⟨hlt, fun hl => hR ⟨hlt, hl⟩⟩ hko
          · exact Nat.le_of_not_lt hlt
        obtain ⟨-, J⟩ := B.new k b' hk' hk
        rcases (J j hj').2 with ⟨l, -⟩ | ⟨-, lt⟩
        · omega
        · rw [heq, bumpRk_self] at lt
          have := hc k
          omega

/-! ## The graphs from `RG` and the graph facts -/

/-- **A rank ends the chains of passed blocks.** -/
theorem chainsEnd_of_rk {ρ : Nat → Nat} {bl : Map Blob} (h : DownRk ρ bl) : ChainsEnd bl := fun x =>
  Subrelation.accessible (q := fun t o => Byp bl o t) (r := fun a b => ρ a < ρ b)
    (fun {t o'} hb => by
      obtain ⟨j, e, rfl⟩ := hb
      exact ((h o' _ e).2 j (List.mem_singleton_self j)).2)
    ((measure ρ).wf.apply x)

/-- **`RG` and the graph facts give the block graph and the complete graph.** -/
theorem bg_gx_of {g : Gen Map} (R : RG g) (G : GI o g) : BG g ∧ GX g := by
  obtain ⟨ρ, hρ⟩ := R.rk.2.1
  refine ⟨⟨R.rk.1, fun k b hk => ⟨(hρ k b hk).1, R.lab k b hk, (G.fin k b hk).1, fun j hj => ?_⟩⟩,
    G.full, chainsEnd_of_rk hρ⟩
  rcases finTs_cases hj with ⟨x, hx, rfl⟩ | hj'
  · obtain ⟨a1, a2, -⟩ := (G.fin k b hk).2 x hx
    exact ⟨a1, a2, fun h => absurd rfl h⟩
  · have l1 := ((hρ k b hk).2 j hj').1
    have l2 := R.rk.2.2 k b hk j hj'
    refine ⟨l1, l2, fun ha => ?_⟩
    obtain ⟨b2, e2⟩ := Option.isSome_iff_exists.mp (G.full _ l1 l2)
    refine ⟨b2, e2, fun hp => ha ?_⟩
    have := R.ar k b j b2 hk (by rw [getJmps_eq]; exact hj') e2
    rw [hp] at this
    exact List.eq_nil_of_length_eq_zero this

/-- **The graph facts from the graphs** and no block leading to `o`. -/
theorem gi_of {g : Gen Map} (hd : g.drop = false) (hbg : BG g) (hgx : GX g) (hn : NoInto g o) : GI o g :=
  ⟨hd, hgx.1, fun k b hk => ⟨(hbg.blk k b hk).2.2.1, fun x hx => by
    have hm : (⟨[], x⟩ : Jmp) ∈ finTs b.fin := by rw [hx]; simp [finTs]
    obtain ⟨a1, a2, -⟩ := (hbg.blk k b hk).2.2.2 _ hm
    exact ⟨a1, a2, hn k b hk _ hm⟩⟩⟩

/-! ## `+soft-done` -/

/-- **`+soft-done` over a list raises `re`, and keeps the graph facts and that no block leads to an
old label `o`** (as `Raw.rg_softDoneL`). -/
theorem fin_softDoneL : ∀ (l : List (Nat × SoftCall)) {g g' : Gen Map} {u : Unit}, RG g →
    (∀ p ∈ l, SoftEnt g p.2) → l.Pairwise SoftApart →
    (softDoneL softEmit l : CM Map Unit) g = some (u, g') →
    g.re ≤ g'.re ∧ (GI o g → NoInto g o → o < g.bo → GI o g' ∧ NoInto g' o)
  | [], g, g', u, h, _, _, e => by
    simp only [softDoneL, pure_apply, Option.some.injEq, Prod.mk.injEq] at e
    obtain ⟨-, rfl⟩ := e
    exact ⟨Nat.le_refl _, fun G N _ => ⟨G, N⟩⟩
  | (x, s) :: rest, g, g', u, h, hE, hP, e => by
    simp only [softDoneL] at e
    obtain ⟨u1, g1, e1, e2⟩ := bind_some e
    obtain ⟨R1, F1, K1⟩ := rg_softEmit h (hE _ List.mem_cons_self) e1
    have hP' := List.pairwise_cons.mp hP
    have IH := fin_softDoneL rest R1 (fun p hp => (hE p (List.mem_cons_of_mem _ hp)).keep h
      (fun y hlt hy => K1 y hlt (fun hl => by
        rcases hy with rfl | rfl
        · exact (hP'.1 p hp _ hl).1 rfl
        · exact (hP'.1 p hp _ hl).2 rfl)) F1.bo) hP'.2 e2
    have gm := gm_softEmit (Map := Map) (o := o) x s
    refine ⟨Nat.le_trans (gm.re _ _ _ e1) IH.1, fun G N ho => ?_⟩
    have G1 := gm.gi _ _ _ e1 G
    have N1 := noInto_softEmit h (hE _ List.mem_cons_self) e1 ho N
      (fun k b' hk y hy => ((G1.fin k b' hk).2 y hy).2.2)
    exact IH.2 G1 N1 (Nat.lt_of_lt_of_le ho F1.bo)

/-- **`SoftDoneFin` from the answer of `+soft-done`** (track W16): on a state with `RG`, the soft
clause (`SoftMapOK`) and the entry `o` a made label, for a `tapS` that lists the entries of the map,
each key once (`+tap:by`: `Raw.softDoneSt_treap`'s two facts).  The graphs are kept: `GI` by
`gm_softEmit`, `NoInto` by `noInto_softEmit`, `RG` by `Raw.rg_softDoneL`, and `bg_gx_of`. -/
theorem softDoneFin_of {tapS : Map SoftCall → List (Nat × SoftCall)}
    (hT : ∀ m x, x ∈ tapS m → HoonMap.get m x.1 = some x.2) (hN : ∀ m, ((tapS m).map Prod.fst).Nodup)
    {g3 : GenSf Map} (R : RG g3.g) (H : SoftMapOK g3.g g3.soft) (ho : o < g3.g.bo)
    (hs : ∃ g3', softDone softEmit tapS g3 = some g3') : SoftDoneFin tapS g3 o := by
  obtain ⟨g3', e⟩ := hs
  have e' := e
  unfold softDone at e'
  rw [if_neg (by rw [R.drop]; exact Bool.false_ne_true)] at e'
  obtain ⟨⟨u, g'⟩, e1, rfl⟩ := Option.map_eq_some_iff.mp e'
  obtain ⟨hE, hP⟩ := softList_of_map hT (hN _) H
  have F := fin_softDoneL (o := o) _ R hE hP e1
  obtain ⟨R', -⟩ := rg_softDoneL _ R hE hP e1
  refine ⟨_, e, F.1, fun hbg hgx hn => ?_⟩
  obtain ⟨G', N'⟩ := F.2 (gi_of R.drop hbg hgx hn) hn ho
  obtain ⟨B', X'⟩ := bg_gx_of R' G'
  exact ⟨B', X', N'⟩

variable {S : Type} [HoonSet S]

/-- **`SoftDoneFin` at the finish from the answer of `+soft-done`** (track W16): after the `%done`
run, `+need-ord-alloc-regs` and `+coerce-lazy`, at the run's entry: `RG` and the soft clause as in
`Raw.softDoneSt_of_end`, the entry made (`JFit` of the run's jump, quiet steps after). -/
theorem softDoneFin_fin {env : CallEnv} {snd : Nomm → NeedOrd → Bool} {nm : Nomm} {ord : NeedOrd} {less : Cape}
    {tapS : Map SoftCall → List (Nat × SoftCall)}
    (hT : ∀ m x, x ∈ tapS m → HoonMap.get m x.1 = some x.2) (hN : ∀ m, ((tapS m).map Prod.fst).Nodup)
    {nex : NextL S} {g1 : GenSf Map} {nedF : Need} {g2 : Gen Map} {u : Unit} {g3 : GenSf Map}
    (h1 : runLCS2 (S := S) (Map := Map) env snd Option.none nm CGoalL.done [] (GenSf.ofGen gen0) = some (nex, g1))
    (h2 : (needOrdAllocRegs ord : CM Map Need) g1.g = some (nedF, g2))
    (h3 : coerceLazyLS nedF less nex.th.there nex.laz (⟨g2, g1.soft⟩ : GenSf Map) = some (u, g3))
    (hs : ∃ g3', softDone softEmit tapS g3 = some g3') : SoftDoneFin tapS g3 nex.th.there := by
  have P := runOK_runLCS2 env snd nm Option.none _ _ _ _ _ h1 rg_gen0
    ⟨trivial, (fun _ _ e => by cases e), (fun x hx => False.elim hx), softI_empty _, fun x hp => absurd hp (pl_empty x)⟩
  have q2 := (kdl_qm_needOrd ord).q _ _ _ h2
  obtain ⟨R2, -⟩ := rg_quiet (T := fun _ => True) P.rg q2
  have H2 : SoftMapOK (⟨g2, g1.soft⟩ : GenSf Map).g (⟨g2, g1.soft⟩ : GenSf Map).soft := P.soft.ok.quiet P.rg q2
  have q3 := (qs_coerceLazyLS nedF less _ _).q _ _ _ h3
  obtain ⟨R3, -⟩ := rg_quiet (T := fun _ => True) R2 q3
  have l1 : nex.th.there < g1.g.bo := P.jf.2.1
  have l2 : g2.bo = g1.g.bo := q2.2
  have l3 : g3.g.bo = g2.bo := q3.2
  exact softDoneFin_of hT hN R3 (SoftMapOK.coerce h3 R2 H2) (by omega) hs

#check @noInto_softEmit
#check @chainsEnd_of_rk
#check @bg_gx_of
#check @gi_of
#check @fin_softDoneL
#check @softDoneFin_of
#check @softDoneFin_fin
#print axioms softDoneFin_of
#print axioms softDoneFin_fin

#check @FinLit
#check @GI
#check @GM
#check @orm_softCutsM
#check @orm_softConsM
#check @gm_softEmit
#print axioms gm_softEmit

end Comp
end SkaModel
end Formalization
