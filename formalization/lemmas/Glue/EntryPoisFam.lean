import lemmas.Glue.EntryPoisRun
import lemmas.Ska.DownParVRun
import lemmas.Ska.UnaryRun
import lemmas.Ska.RawStRunLCH
import lemmas.Ska.DefFirstRunStraight
import lemmas.Ska.DownParTreeLeap

/-!
# The run invariant `PoisSt` as a family over the goal stack (track H15, 2026-12-09)

H14's `PoisSt g Rq ctx gd` (`Glue/EntryPoisRun.lean`) is a fact of the state.  The run calculus (`kur_runH`) runs a
family `IG : List (GEl S Γ) → GenSf Map → Prop` over the goal stack.  Here `PoisFam` is `PoisSt` with what the stack
asks of the annotation, the ghost of an element being its MARKS (the test registers of the pending `+fork`s, the
mark law of track C9w, `rc :: γ`):

* at the TARGETS of every element's goal, the facts are on marks of the stack (a `%6` branch's entries are required
  the side of its fork's test register until the `brn`; at the top, with no mark, no facts: `poisSt_kerf`'s `hcth`);
* at every LAZY ENTRY of every element's trees (`elEnts`), `KernGate`: the facts and the guards name registers below
  `re` and none of the registers of that entry's need, read through the view's `vmap` (what `+kern-need` writes
  there).  EXECUTED at the end of the top run (`checks/Glue/MonoLeavesPoisEndCheck.lean`).  H14's stronger form "no
  facts and no guards at the lazy entries" is FALSE there (every nomm: the lazy entries include the top `brn`'s
  targets, whose facts come from its edges, and `~` reaches them).

**`gFam_poisFam`**: the seven stack laws at the frame "a sub-run enters and leaves with no mark", from one lemma
(`PoisFam.sub`: the elements' targets covered, their lazy entries UNDER the old ones (`EntUnder`: same label, need
registers inside, since track H16), the marks kept).  The laws `drop` (`poisFam_drop`) and, since track H16, `leap`
(**`poisFam_leap`**: `entUnder_leap`, every lazy entry of `+leap`'s rest and parts is under one of the goal's tree,
by `allE_leap` at the clause `leapKeeps_entUnder` off two root labels; `KernGate.mono`) are proved.

**`poisCtxKerf_of_end`**: `PoisCtxKerf` of the ring-free whole-subject run from ONE named premise, `PoisRunEnd` (the
family at the end of the top run, at the stack of the result alone with no mark), by `PoisFam.top_end`, H14's
`poisSt_kerf` (its gate generalized here to `KernGate`), the run's structural post (`runOK_runLCH`: no drop, labels
below `bo`, the result's jump fitting with no argument), the count (`keyDK_runLCH`: the tree's registers below `re`)
and `RawSt` after `+kerf` (no jump to `0`).  `PoisRunEnd` is what `kur_runH` would give from the family's step fields
once the calculus has an op class on its neutral steps and its block bodies (Gaps, H15).

The calculus' step fields (`KUStepsGS`) are NOT stated for this family: as track HT2 found for a family about block
contents, the neutral class `NCRh true` holds `+add-ops` of ANY ops (`NC.addOps'`) and `hop` / `tail` take ANY body
(`BlobOk true` asks `par = []` only), and `PoisSt` is not kept by an op that reads a guarded register or writes a
register its target's facts tell (Gaps, H15).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization
namespace SkaModel
namespace Glue

open Nock Opt Path Comp Raw

variable {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map] [HoonMapKeys Map]

/-! ## The family -/

/-- The trees of a stack element: its goal's (a `%next` goal) and its riders'. -/
def elLazs {Γ : Type} (e : GEl S Γ) : List (Lazy S) :=
  match e.1 with
  | CGoalL.next laz _ => laz :: e.2.1
  | _ => e.2.1

/-- **The lazy entries of a stack element's trees**, each with its tree. -/
def elEnts {Γ : Type} (e : GEl S Γ) : List (Nat × Lazy S) := (elLazs e).flatMap entries

/-- **One element of the stack on the annotation**: facts at its goal's targets on a mark (`M`), `KernGate` at its
lazy entries. -/
def PoisEl {Γ : Type} (c : Map (Nat × List Nat)) (R : Nat) (ctx : Nat → BrFacts) (gd : Nat → Nat → Nat → Bool → Prop)
    (M : Nat → Prop) (e : GEl S Γ) : Prop :=
  (∀ o ∈ gTgts e.1, ∀ t v, ctx o t = some v → M t) ∧ ∀ x ∈ elEnts e, KernGate c R ctx gd x.1 x.2.sure.ned

/-- **The run invariant over the goal stack** (track H15): where the state does not drop, `PoisSt` with an annotation
whose facts at the stack's targets are on the stack's marks and that meets `KernGate` at the stack's lazy entries. -/
def PoisFam (Gs : List (GEl S (List Nat))) (s : GenSf Map) : Prop :=
  s.g.drop = false → ∃ Rq ctx gd, PoisSt s.g Rq ctx gd ∧
    ∀ e ∈ Gs, PoisEl s.g.cond s.g.re ctx gd (fun t => ∃ e' ∈ Gs, t ∈ e'.2.2) e

/-- **An entry under a list of entries** (track H16): one of them has its label and a need with all its registers. -/
def EntUnder (L : List (Nat × Lazy S)) (x : Nat × Lazy S) : Prop :=
  ∃ y ∈ L, y.1 = x.1 ∧ ∀ r, NMem x.2.sure.ned r → NMem y.2.sure.ned r

theorem EntUnder.of_mem {L : List (Nat × Lazy S)} {x : Nat × Lazy S} (h : x ∈ L) : EntUnder L x :=
  ⟨x, h, rfl, fun _ h => h⟩

/-- `KernGate` is antitone in the need's registers. -/
theorem KernGate.mono {c : Map (Nat × List Nat)} {R o : Nat} {ctx : Nat → BrFacts} {gd : Nat → Nat → Nat → Bool → Prop}
    {ned ned' : Need} (h : KernGate c R ctx gd o ned) (hs : ∀ y, NMem ned' y → NMem ned y) : KernGate c R ctx gd o ned' :=
  ⟨fun t v hv => ⟨(h.1 t v hv).1, fun y hy => (h.1 t v hv).2 y (hs y hy)⟩,
    fun q t v hg => ⟨⟨(h.2 q t v hg).1.1, fun y hy => (h.2 q t v hg).1.2 y (hs y hy)⟩,
      ⟨(h.2 q t v hg).2.1, fun y hy => (h.2 q t v hg).2.2 y (hs y hy)⟩⟩⟩

/-- `KernGate` at the entries of `L` gives it at an entry under `L`. -/
theorem EntUnder.kernGate {c : Map (Nat × List Nat)} {R : Nat} {ctx : Nat → BrFacts} {gd : Nat → Nat → Nat → Bool → Prop}
    {L : List (Nat × Lazy S)} {x : Nat × Lazy S} (h : EntUnder L x) (hK : ∀ y ∈ L, KernGate c R ctx gd y.1 y.2.sure.ned) :
    KernGate c R ctx gd x.1 x.2.sure.ned :=
  let ⟨y, hy, hl, hs⟩ := h
  hl ▸ (hK y hy).mono hs

/-- **`PoisFam` at another stack** whose elements' targets are those of elements of the old one and whose lazy entries
are under theirs (`EntUnder`, since track H16), and which keeps the old marks. -/
theorem PoisFam.sub {Gs Gs' : List (GEl S (List Nat))} {s : GenSf Map} (h : PoisFam Gs s)
    (hc : ∀ e ∈ Gs', ∃ e0 ∈ Gs, (∀ o ∈ gTgts e.1, o ∈ gTgts e0.1) ∧ ∀ x ∈ elEnts e, EntUnder (elEnts e0) x)
    (hm : ∀ e ∈ Gs, ∀ t ∈ e.2.2, ∃ e' ∈ Gs', t ∈ e'.2.2) : PoisFam Gs' s := fun hd => by
  obtain ⟨Rq, ctx, gd, P, hE⟩ := h hd
  refine ⟨Rq, ctx, gd, P, fun e he => ?_⟩
  obtain ⟨e0, he0, ht, hx⟩ := hc e he
  have E := hE e0 he0
  exact ⟨fun o ho t v hv => let ⟨e1, he1, ht1⟩ := E.1 o (ht o ho) t v hv; hm e1 he1 t ht1,
    fun x hx' => (hx x hx').kernGate E.2⟩

/-- `PoisFam` when only the top element changes, to one with no more targets, lazy entries under the old ones and the
same marks. -/
theorem PoisFam.top {e e' : GEl S (List Nat)} {Gs : List (GEl S (List Nat))} {s : GenSf Map} (h : PoisFam (e :: Gs) s)
    (ht : ∀ o ∈ gTgts e'.1, o ∈ gTgts e.1) (hx : ∀ x ∈ elEnts e', EntUnder (elEnts e) x) (hg : e'.2.2 = e.2.2) :
    PoisFam (e' :: Gs) s :=
  h.sub (fun x hx' => by
      rcases List.mem_cons.mp hx' with rfl | hx'
      · exact ⟨e, List.mem_cons_self .., ht, hx⟩
      · exact ⟨x, List.mem_cons_of_mem _ hx', fun _ h => h, fun _ h => .of_mem h⟩)
    fun x hx' t htx => by
      rcases List.mem_cons.mp hx' with rfl | hx'
      · exact ⟨e', List.mem_cons_self .., hg ▸ htx⟩
      · exact ⟨x, List.mem_cons_of_mem _ hx', htx⟩

/-- The lazy entries of a `%next` element: its tree's and its riders'. -/
theorem mem_elEnts_next {Γ : Type} {laz : Lazy S} {th : Jmp} {R : List (Lazy S)} {γ : Γ} {x : Nat × Lazy S} :
    x ∈ elEnts ((CGoalL.next laz th, R, γ) : GEl S Γ) ↔ ∃ l ∈ laz :: R, x ∈ entries l := by
  simp only [elEnts, elLazs, List.mem_flatMap]

/-- The bunt tree has no lazy entry. -/
theorem entries_bunt : entries (Lazy.ofSure (Sure.bunt : Sure S)) = [] := entries_ofSure _

/-- **At the start**: the invariant at `gen0` with no facts and no guards, at any stack with no target and no tree
(`[(%done, [], γ)]`). -/
theorem poisFam_gen0 {Gs : List (GEl S (List Nat))} (hG : ∀ e ∈ Gs, gTgts e.1 = [] ∧ elEnts e = []) :
    PoisFam Gs (GenSf.ofGen (gen0 : Comp.Gen Map)) := fun _ =>
  ⟨fun _ => Option.none, fun _ => noF, fun _ => noG, poisSt_gen0 _, fun e he => by
    obtain ⟨h1, h2⟩ := hG e he
    exact ⟨fun o ho => by rw [h1] at ho; exact absurd ho List.not_mem_nil,
      fun x hx => by rw [h2] at hx; exact absurd hx List.not_mem_nil⟩⟩

/-- **The stack laws** (track H15): perm, swap, shelve, dup0, reset keep the targets, lazy entries and marks;
a sub-run enters and leaves with no mark (the frame `(· = [])`), the caller's marks kept in the frame element. -/
theorem gFam_poisFam : GFam (S := S) (PoisFam (S := S) (Map := Map)) (some ⟨(· = []), [], rfl⟩) where
  perm s hp h := h.sub (fun e he => ⟨e, hp.symm.subset he, fun _ h => h, fun _ h => .of_mem h⟩)
    fun e he t ht => ⟨e, hp.subset he, ht⟩
  swap s h := h.top (fun _ h => h) (fun x hx => .of_mem <| by
      obtain ⟨l, hl, hx⟩ := mem_elEnts_next.mp hx
      refine mem_elEnts_next.mpr ⟨l, ?_, hx⟩
      simp only [List.mem_cons] at hl ⊢
      rcases hl with hl | hl | hl
      · exact Or.inr (Or.inl hl)
      · exact Or.inl hl
      · exact Or.inr (Or.inr hl)) rfl
  shelve s h := h.top (fun _ h => h) (fun x hx => .of_mem <| by
      obtain ⟨l, hl, hx⟩ := mem_elEnts_next.mp hx
      rcases List.mem_cons.mp hl with rfl | hl
      · rw [entries_bunt] at hx; exact absurd hx List.not_mem_nil
      · exact mem_elEnts_next.mpr ⟨l, hl, hx⟩) rfl
  dup0 {G R γ Gs} s hG h := h.sub (fun e he => by
      rcases List.mem_cons.mp he with rfl | he
      · refine ⟨(G, R, γ), List.mem_cons_self .., fun _ h => h, fun x hx => .of_mem ?_⟩
        cases G with
        | next laz th => exact absurd rfl (hG laz th)
        | pick _ _ => simp [elEnts, elLazs] at hx
        | done => simp [elEnts, elLazs] at hx
      · exact ⟨e, he, fun _ h => h, fun _ h => .of_mem h⟩)
    fun e he t ht => ⟨e, List.mem_cons_of_mem _ he, ht⟩
  enter {g R γ0 Gs} s h := ⟨[], rfl, h.sub (fun e he => by
      simp only [List.mem_cons] at he
      rcases he with rfl | rfl | he
      · exact ⟨(g, R, γ0), List.mem_cons_self .., fun _ h => h, fun x hx => .of_mem <| by
          cases g <;> simpa [elEnts, elLazs] using hx⟩
      · exact ⟨(g, R, γ0), List.mem_cons_self .., fun o ho => by simp [gTgts] at ho,
          fun x hx => by simp [elEnts, elLazs] at hx⟩
      · exact ⟨e, List.mem_cons_of_mem _ he, fun _ h => h, fun _ h => .of_mem h⟩)
    fun e he t ht => by
      rcases List.mem_cons.mp he with rfl | he
      · exact ⟨(CGoalL.done, [], γ0), List.mem_cons_of_mem _ (List.mem_cons_self ..), ht⟩
      · exact ⟨e, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ he), ht⟩⟩
  leave {x R γ γ0 Gs} s h := by
    obtain ⟨hγ, h⟩ := h
    change γ = [] at hγ
    subst hγ
    refine h.sub (fun e he => ?_) fun e he t ht => ?_
    · rcases List.mem_cons.mp he with rfl | he
      · exact ⟨(x, R, []), List.mem_cons_self .., fun _ h => h, fun y hy => .of_mem <| by
          cases x <;> simpa [elEnts, elLazs] using hy⟩
      · exact ⟨e, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ he), fun _ h => h, fun _ h => .of_mem h⟩
    · simp only [List.mem_cons] at he
      rcases he with rfl | rfl | he
      · exact absurd ht List.not_mem_nil
      · exact ⟨(x, R, γ0), List.mem_cons_self .., ht⟩
      · exact ⟨e, List.mem_cons_of_mem _ he, ht⟩
  reset {g R γ Gs} s h := ⟨γ, h⟩

/-- **The law `drop`** (track H15): a tree `+none-equivalent` accepts is replaced by the bunt tree, which has no lazy
entry. -/
theorem poisFam_drop {laz : Lazy S} {th : Jmp} {R : List (Lazy S)} {γ : List Nat} {Gs : List (GEl S (List Nat))}
    {s : GenSf Map} (h : PoisFam ((CGoalL.next laz th, R, γ) :: Gs) s) :
    PoisFam ((CGoalL.next (Lazy.ofSure Sure.bunt) th, R, γ) :: Gs) s :=
  h.top (fun _ h => h) (fun x hx => .of_mem <| by
      obtain ⟨l, hl, hx⟩ := mem_elEnts_next.mp hx
      rcases List.mem_cons.mp hl with rfl | hl
      · rw [entries_bunt] at hx; exact absurd hx List.not_mem_nil
      · exact mem_elEnts_next.mpr ⟨l, List.mem_cons_of_mem _ hl, hx⟩) rfl

/-- **One node of `+lazy-leap` keeps "under the entries of `L`"** off a label `t0`: both parts' needs have registers of
the node's need (`lzS_regs`). -/
theorem leapKeeps_entUnder (L : List (Nat × Lazy S)) (t0 p s : Nat) :
    LeapKeeps p s fun o (sur : Sure S) => o ≠ t0 → ∃ y ∈ L, y.1 = o ∧ ∀ r, NMem sur.ned r → NMem y.2.sure.ned r :=
  fun o sur cut sb sr hc hs hQ =>
    have k : ∀ r, NMem sb.ned r ∨ NMem sr.ned r → NMem sur.ned r := fun r hr =>
      (lzS_regs hc hs r hr).resolve_right fun h => absurd h.2 (Nat.not_lt_zero _)
    ⟨fun ho => let ⟨y, hy, hl, hn⟩ := hQ ho; ⟨y, hy, hl, fun r hr => hn r (k r (Or.inl hr))⟩,
      fun ho => let ⟨y, hy, hl, hn⟩ := hQ ho; ⟨y, hy, hl, fun r hr => hn r (k r (Or.inr hr))⟩⟩

/-- **The lazy entries of `+leap`'s rest and parts are under the goal's tree's entries** (track H16): `allE_leap` at
the clause "under the tree's entries, off the roots' label `t0`" (the roots are not lazy entries), at the two roots
`0` and `1`. -/
theorem entUnder_leap {laz rest : Lazy S} {q r : Nomm} {bys : List (Lazy S)} (h : leap laz q r = some (some (rest, bys))) :
    ∀ l ∈ rest :: bys, ∀ x ∈ entries l, EntUnder (entries laz) x := by
  have A : ∀ t0, AllE (fun o (sur : Sure S) => o ≠ t0 → ∃ y ∈ entries laz, y.1 = o ∧ ∀ r, NMem sur.ned r →
      NMem y.2.sure.ned r) (fEs (rest :: bys) t0) := fun t0 =>
    allE_leap (fun p s => leapKeeps_entUnder (entries laz) t0 p s) (fun h0 => absurd rfl h0) h fun e he h0 => by
      rcases List.mem_cons.mp he with rfl | he
      · exact absurd rfl h0
      · exact ⟨e, he, rfl, fun _ h => h⟩
  intro l hl x hx
  have hm : ∀ t0, x ∈ fEs (rest :: bys) t0 := fun t0 => List.mem_flatMap.mpr ⟨l, hl, List.mem_cons_of_mem _ hx⟩
  by_cases h0 : x.1 = 0
  · exact A 1 x (hm 1) (by omega)
  · exact A 0 x (hm 0) h0

/-- **The law `leap`** (track H16): the rest of the goal's tree and its parts (the new riders) have their lazy entries
under the tree's (`entUnder_leap`), so `KernGate` holds there (`KernGate.mono`); the targets and the marks are
kept. -/
theorem poisFam_leap {laz rest : Lazy S} {q r : Nomm} {bys : List (Lazy S)} {th : Jmp} {R : List (Lazy S)}
    {γ : List Nat} {Gs : List (GEl S (List Nat))} {s : GenSf Map} (hp : leap laz q r = some (some (rest, bys)))
    (h : PoisFam ((CGoalL.next laz th, R, γ) :: Gs) s) : PoisFam ((CGoalL.next rest th, bys ++ R, γ) :: Gs) s :=
  h.top (fun _ h => h) (fun x hx => by
      obtain ⟨l, hl, hx⟩ := mem_elEnts_next.mp hx
      have up : l ∈ rest :: bys → EntUnder (elEnts ((CGoalL.next laz th, R, γ) : GEl S (List Nat))) x := fun hl' =>
        let ⟨y, hy, e1, e2⟩ := entUnder_leap hp l hl' x hx
        ⟨y, mem_elEnts_next.mpr ⟨laz, List.mem_cons_self .., hy⟩, e1, e2⟩
      simp only [List.mem_cons, List.mem_append] at hl
      rcases hl with rfl | hb | hR
      · exact up List.mem_cons_self
      · exact up (List.mem_cons_of_mem _ hb)
      · exact .of_mem (mem_elEnts_next.mpr ⟨l, List.mem_cons_of_mem _ hR, hx⟩)) rfl

/-- **The end of the top run on the family** (track H15): at the stack of the result alone with no mark, no facts at
the result's target and `KernGate` at its lazy entries. -/
theorem PoisFam.top_end {nex : NextL S} {g : Comp.Gen Map} (h : PoisFam [(nex.goal, [], ([] : List Nat))] (GenSf.ofGen g))
    (hd : g.drop = false) : ∃ Rq ctx gd, PoisSt g Rq ctx gd ∧ (∀ t, ctx nex.th.there t = Option.none) ∧
      ∀ e ∈ entries nex.laz, KernGate g.cond g.re ctx gd e.1 e.2.sure.ned := by
  obtain ⟨Rq, ctx, gd, P, hE⟩ := h hd
  obtain ⟨h1, h2⟩ := hE _ List.mem_cons_self
  refine ⟨Rq, ctx, gd, P, fun t => ?_, fun e he => h2 e (mem_elEnts_next.mpr ⟨nex.laz, List.mem_cons_self .., he⟩)⟩
  cases hc : ctx nex.th.there t with
  | none => rfl
  | some v =>
    obtain ⟨e', he', ht⟩ := h1 nex.th.there (by simp [NextL.goal, gTgts]) t v hc
    rw [List.mem_singleton] at he'; subst he'; exact absurd ht List.not_mem_nil

section End
variable (S Map)

/-- **The family at the end of the top run** (named run fact, track H15; kind S, poison): on a nomm of `C`, at the end
of the run `R` from `gen0` toward `%done`, `PoisFam` at the stack of the result alone with no mark: an annotation of
the unproxied view with no facts at the result's target and `KernGate` at its lazy entries.  EXECUTED
(`checks/Glue/MonoLeavesPoisEndCheck.lean`: `nm1` and all 792 nomms of `famA`, `famD`, `famE`). -/
def PoisRunEnd (R : Nomm → CGoalL S → List Nat → CM Map (NextL S)) (C : Nomm → Prop) : Prop :=
  ∀ nm, C nm → ∀ (nex : NextL S) (g1 : Comp.Gen Map), R nm (CGoalL.done : CGoalL S) [] gen0 = some (nex, g1) →
    PoisFam [(nex.goal, [], ([] : List Nat))] (GenSf.ofGen g1)

variable {S Map}

/-- **`PoisCtxKerf` from the family at the run's end** (track H15). -/
theorem poisCtxKerf_of_end [Opt.MapKeys Map] (env : CallEnv) (hr : ∀ b, env.ring b = Option.none)
    (snd : Nomm → NeedOrd → Bool) {C : Nomm → Prop} (h : PoisRunEnd S Map (runLCH env snd true Option.none) C) :
    PoisCtxKerf S Map (runLCH env snd true Option.none) C := by
  intro nm hn nex g1 g2 o sub e1 e2
  have P := runOK_runLCH env snd true nm Option.none _ _ _ _ _ e1 rg_gen0
    ⟨trivial, (fun _ _ e => by cases e), (fun x hx => False.elim hx), softI_empty _, fun x hp => absurd hp (pl_empty x)⟩
  obtain ⟨R2, -, -⟩ := (hr_kerf (T := fun _ => True) (A := fun _ => False) nex).run g1 _ g2 P.rg ⟨P.jf, trivial⟩ e2
  refine ⟨jmpPos_of_rawSt R2.rawSt, ?_⟩
  obtain ⟨Rq, ctx, gd, hP, hcth, hE⟩ := (h nm hn nex g1 e1).top_end P.rg.drop
  have G := gxl_of_gxd (keyDK_runLCH env hr snd nm e1)
  have hN : ∀ e ∈ (g1.bo, nex.laz) :: entries nex.laz, ∀ x, NMem e.2.sure.ned x → x < g1.re := by
    intro e he x hx
    refine G.2 x ?_
    rcases List.mem_cons.mp he with rfl | he
    · exact List.mem_append_left _ ((mem_flatten _ _).mpr hx)
    · exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨e, he, (mem_flatten _ _).mpr hx⟩)
  have hfresh : ∀ k b, HoonMap.get g1.blocks k = some b → ∀ j bo, (j, bo) ∈ edgeOuts b.fin → j.there ≠ g1.bo :=
    fun k b hb j bo hj => Nat.ne_of_lt (P.rg.rk.2.2 k b hb j (by rw [← getJmps_eq]; exact edgeOuts_mem hj))
  have hpar : ∀ bt, HoonMap.get g1.blocks nex.th.there = some bt → bt.par = [] := fun bt hb => by
    have e := P.jf.2.2.1 bt hb
    rw [P.args] at e
    exact List.eq_nil_of_length_eq_zero e.symm
  obtain ⟨rfl, P2⟩ := poisSt_kerf hP e2 P.rg.drop hfresh (Nat.ne_of_lt P.jf.2.1) P.args hpar hcth hN hE
  exact ⟨_, _, P2.kerfAnn⟩

end End

end Glue
end SkaModel
end Formalization

open Formalization SkaModel Glue in
#check @Glue.PoisRunEnd
open Formalization SkaModel Glue in
#check @Glue.poisCtxKerf_of_end
open Formalization SkaModel Glue in
#print axioms Glue.poisCtxKerf_of_end
open Formalization SkaModel Glue in
#check @Glue.elLazs
open Formalization SkaModel Glue in
#check @Glue.elEnts
open Formalization SkaModel Glue in
#check @Glue.PoisEl
open Formalization SkaModel Glue in
#check @Glue.PoisFam
open Formalization SkaModel Glue in
#check @Glue.PoisFam.sub
open Formalization SkaModel Glue in
#check @Glue.PoisFam.top
open Formalization SkaModel Glue in
#check @Glue.mem_elEnts_next
open Formalization SkaModel Glue in
#check @Glue.entries_bunt
open Formalization SkaModel Glue in
#check @Glue.poisFam_gen0
open Formalization SkaModel Glue in
#check @Glue.gFam_poisFam
open Formalization SkaModel Glue in
#check @Glue.poisFam_drop
open Formalization SkaModel Glue in
#check @Glue.PoisFam.top_end
open Formalization SkaModel Glue in
#print axioms Glue.gFam_poisFam
open Formalization SkaModel Glue in
#print axioms Glue.PoisFam.top_end
open Formalization SkaModel Glue in
#check @Glue.EntUnder
open Formalization SkaModel Glue in
#check @Glue.KernGate.mono
open Formalization SkaModel Glue in
#check @Glue.EntUnder.kernGate
open Formalization SkaModel Glue in
#check @Glue.leapKeeps_entUnder
open Formalization SkaModel Glue in
#check @Glue.entUnder_leap
open Formalization SkaModel Glue in
#check @Glue.poisFam_leap
open Formalization SkaModel Glue in
#print axioms Glue.poisFam_leap
