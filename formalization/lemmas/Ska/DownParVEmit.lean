import lemmas.Ska.DownParVSoft
import lemmas.Ska.RawStSoftEmit
import lemmas.Ska.CoerceOKOf
import lemmas.Ska.TotInvSoftReq
import lemmas.Ska.TotInvGenRun
import lemmas.Ska.RunTotalEmit

/-!
# `DPV` through `+soft-done` (track C6)

C5's state fact `DS` (`Ska/DownParVSoft.lean`) carried through one `+soft-emit` (`ds_softEmit`, its
four paths: no tries, the flag path, the free path, `%mean`), then through `+soft-done`'s loop, to
`SoftDoneDP` (`softDoneDP_of`).

* **`softCutM_sub`**, `softCutsM_sub`, `softTriesP_sub`: every need `+soft-cut` hands on (and every
  try) is a part of a need of `req`, for ANY predicate of needs closed under sub-needs (a need whose
  registers are a sublist of another's).  `softTries_mem` is the membership instance (the tries'
  registers are registers of `req`); O45's `softCutsM_nd` (`TotInvSoftDone.lean`) is the `NdLt`
  instance.
* `noCyc_back`, `rfrom_hopB`, `rfrom_noJ`, **`rfrom_liftTo`** (a path whose end the changed label
  does not reach survives the change), **`rfrom_add`** (a state that only adds blocks has the old
  paths), `rfrom_sameFin`, `okAt_ge`, `emit_facts`, `emir_facts`.
* **`ds_tryFold`**: the fold of `+mono-try-call` over the tries (the free path) keeps `DS`.
* `FailR` (what `fail` reaches: new labels with nothing, or labels `last` reaches that reach neither
  `last` nor `head`), `failR_of`, **`ds_softFlagR`** (C5's `ds_softFlag` from `FailR`); `PlainR`,
  `plainR_of` (`out` reaches none of `head`, `last`, `plain`, from `NoCyc` and `hl`).
* `MeanRub`, `EmitPre` (the premises that are not run facts; EXECUTED by
  `checks/Ska/DownParDistCheck.lean` and `DownParEmitCheck.lean`); **`ds_softEmit`**: one
  `+soft-emit` keeps `DS`, on its four paths.
* **`ds_softDoneL`**: the loop of `+soft-done` keeps `DS` (with `RG` and `SoftEnt`, as `rg_softDoneL`).
* `SoftEntEnd` (`softEnt_fin`'s clause; `softEntEnd_of` from `RunPre`, `SoftCases`, `CovNode`),
  `SoftDonePre` (`ArgLt` where `+soft-done` starts and `EmitPre` at each entry); **`softDoneDP_of`**:
  `SoftDoneDP` from them; `softDoneDP_treap`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization
namespace SkaModel
namespace Raw

open Nock Opt Comp Lazy

variable {Map : Type → Type} [HoonMap Map]

/-! ## The tries' needs are parts of the req needs -/

/-- **Every need `+soft-cut` hands on is a part of its own**, for a predicate `P` of needs closed
under sub-needs. -/
theorem softCutM_sub {P : Need → Prop} (hP : ∀ a b, (flattenNeed a).Sublist (flattenNeed b) → P b → P a)
    (axs : List (Nat × Nat)) (sur : NeedOrd) (k : Sock) :
    ∀ (src : Nat) (ned : Need) (g : Comp.Gen Map) (x : List Pole × List (Nat × Nat × Need)) (g' : Comp.Gen Map),
      (softCutM axs sur k src ned : CM Map _) g = some (x, g') → P ned → ∀ t ∈ x.2, P t.2.2
  | _, Need.none, g, x, g', e, hn => by
    unfold softCutM at e
    simp only [pure_apply] at e; cases e
    intro t ht; exact absurd ht List.not_mem_nil
  | src, Need.this r, g, x, g', e, hn => by
    unfold softCutM at e
    rcases hl : axs.lookup r with _ | q
    · simp only [hl] at e
      split at e
      · cases e
      · simp only [pure_apply] at e; cases e
        intro t ht; exact absurd ht List.not_mem_nil
    · simp only [hl] at e
      simp only [pure_apply] at e; cases e
      intro t ht; rw [List.mem_singleton.mp ht]; exact hn
  | src, Need.pair a b, g, x, g', e, hn => by
    have go : ∀ g x g', ((do
        let rh ← re
        let rt ← re
        let (oh, th) ← softCutM axs sur k rh a
        let (ot, tt) ← softCutM axs sur k rt b
        pure (Pole.cel src :: (softSide (Pole.hed src rh) oh th ++ softSide (Pole.tal src rt) ot tt), th ++ tt)) :
          CM Map (List Pole × List (Nat × Nat × Need))) g = some (x, g') → ∀ t ∈ x.2, P t.2.2 := by
      intro g x g' e
      obtain ⟨rh, g1, -, e⟩ := bind_some e
      obtain ⟨rt, g2, -, e⟩ := bind_some e
      obtain ⟨⟨oh, th⟩, g3, e3, e⟩ := bind_some e
      obtain ⟨⟨ot, tt⟩, g4, e4, e⟩ := bind_some e
      simp only [pure_apply] at e; cases e
      intro t ht
      rcases List.mem_append.mp ht with ht | ht
      · exact softCutM_sub hP axs sur k rh a _ (oh, th) _ e3 (hP _ _ (List.sublist_append_left _ _) hn) t ht
      · exact softCutM_sub hP axs sur k rt b _ (ot, tt) _ e4 (hP _ _ (List.sublist_append_right _ _) hn) t ht
    unfold softCutM at e
    split at e
    · simp only [pure_apply] at e; cases e
      intro t ht; exact absurd ht List.not_mem_nil
    · split at e
      · cases e
      · simp only [pure_apply] at e; cases e
        intro t ht; rw [List.mem_singleton.mp ht]; exact hn
      · exact go g x g' e
    · exact go g x g' e
  | src, Need.both r a b, g, x, g', e, hn => by
    have go : ∀ g x g', ((if src = r then crashM else do
        let rh ← re
        let rt ← re
        let (oh, th) ← softCutM axs sur k rh a
        let (ot, tt) ← softCutM axs sur k rt b
        pure (Pole.mov src r :: Pole.cel src ::
          (softSide (Pole.hed src rh) oh th ++ softSide (Pole.tal src rt) ot tt), th ++ tt)) :
          CM Map (List Pole × List (Nat × Nat × Need))) g = some (x, g') → ∀ t ∈ x.2, P t.2.2 := by
      intro g x g' e
      split at e
      · cases e
      obtain ⟨rh, g1, -, e⟩ := bind_some e
      obtain ⟨rt, g2, -, e⟩ := bind_some e
      obtain ⟨⟨oh, th⟩, g3, e3, e⟩ := bind_some e
      obtain ⟨⟨ot, tt⟩, g4, e4, e⟩ := bind_some e
      simp only [pure_apply] at e; cases e
      intro t ht
      rcases List.mem_append.mp ht with ht | ht
      · exact softCutM_sub hP axs sur k rh a _ (oh, th) _ e3
          (hP _ _ ((List.sublist_append_left _ _).trans (List.sublist_cons_self _ _)) hn) t ht
      · exact softCutM_sub hP axs sur k rt b _ (ot, tt) _ e4
          (hP _ _ ((List.sublist_append_right _ _).trans (List.sublist_cons_self _ _)) hn) t ht
    unfold softCutM at e
    rcases hs : softAxis axs (Need.both r a b) with _ | _ | q
    · simp only [hs] at e; simp only [pure_apply] at e; cases e
      intro t ht; exact absurd ht List.not_mem_nil
    · simp only [hs] at e; exact go g x g' e
    · rcases hq : sureAt q sur k with _ | _ | _
      · simp only [hs, hq] at e; cases e
      · simp only [hs, hq] at e; simp only [pure_apply] at e; cases e
        intro t ht; rw [List.mem_singleton.mp ht]; exact hn
      · simp only [hs, hq] at e; exact go g x g' e

/-- **The loop over `req`**: every need it hands on is a part of a need of `req` (or of `acc`), for a
predicate `P` of needs closed under sub-needs. -/
theorem softCutsM_sub {P : Need → Prop} (hP : ∀ a b, (flattenNeed a).Sublist (flattenNeed b) → P b → P a)
    (axs : List (Nat × Nat)) (sur : NeedOrd) (k : Sock) :
    ∀ (req : List (Nat × Need)) (acc : List Pole × List (Nat × Nat × Need)) (g : Comp.Gen Map)
      (x : List Pole × List (Nat × Nat × Need)) (g' : Comp.Gen Map),
      (softCutsM axs sur k req acc : CM Map _) g = some (x, g') → (∀ p ∈ req, P p.2) →
        (∀ t ∈ acc.2, P t.2.2) → ∀ t ∈ x.2, P t.2.2
  | [], acc, g, x, g', e, _, ha => by
    unfold softCutsM at e
    simp only [pure_apply] at e; cases e; exact ha
  | (src, ned) :: rest, acc, g, x, g', e, hr, ha => by
    unfold softCutsM at e
    obtain ⟨⟨o, t⟩, g1, e1, e⟩ := bind_some e
    exact softCutsM_sub hP axs sur k rest _ g1 x g' e (fun p hp => hr p (List.mem_cons_of_mem _ hp))
      fun p hp => (List.mem_append.mp hp).elim
        (softCutM_sub hP axs sur k src ned g (o, t) g1 e1 (hr _ List.mem_cons_self) p) (ha p)

/-- **The tries** are parts of the needs `+soft-cut` hands on, for `P` closed under sub-needs. -/
theorem softTriesP_sub {P : Need → Prop} (hP : ∀ a b, (flattenNeed a).Sublist (flattenNeed b) → P b → P a)
    {tops : List (Nat × Nat × Need)} (h : ∀ t ∈ tops, P t.2.2) : ∀ t ∈ softTriesP tops, P t.2.2 := by
  intro t ht
  unfold softTriesP at ht
  obtain ⟨⟨q, r, n⟩, ha, e⟩ := List.mem_filterMap.mp ht
  have hn := h _ ha
  cases n with
  | none => cases e
  | this _ => cases e
  | pair a b => cases e; exact hn
  | both _ a b => cases e; exact hP _ _ (List.sublist_cons_self _ _) hn

/-- **The membership instance**: every register of a try's need is a register of a need of `req`. -/
theorem softTries_mem {axs : List (Nat × Nat)} {sur : NeedOrd} {k : Sock} {req : List (Nat × Need)}
    {g g' : Comp.Gen Map} {x : List Pole × List (Nat × Nat × Need)}
    (e : (softCutsM axs sur k req ([], []) : CM Map _) g = some (x, g')) :
    ∀ t ∈ softTriesP x.2, ∀ y ∈ flattenNeed t.2.2, ∃ p ∈ req, y ∈ flattenNeed p.2 :=
  softTriesP_sub (P := fun n => ∀ y ∈ flattenNeed n, ∃ p ∈ req, y ∈ flattenNeed p.2)
    (fun a b hs hb y hy => hb y (hs.subset hy))
    (softCutsM_sub (P := fun n => ∀ y ∈ flattenNeed n, ∃ p ∈ req, y ∈ flattenNeed p.2)
      (fun a b hs hb y hy => hb y (hs.subset hy)) axs sur k req ([], []) g x g' e
      (fun p hp y hy => ⟨p, hp, hy⟩) (fun t ht => absurd ht List.not_mem_nil))

#check @softCutM_sub
#check @softCutsM_sub
#check @softTriesP_sub
#check @softTries_mem

variable [HoonMapKeys Map]

/-! ## Paths -/

/-- No path comes back to its start. -/
theorem noCyc_back {bl : Map Blob} (nc : NoCyc bl) {x y : Nat} (h : RFrom bl x y) (hne : x ≠ y) :
    ¬ RFrom bl y x := fun h' => by
  obtain ⟨b, j, hb, hj, hr⟩ := rfrom_inv h hne
  exact nc x b j hb hj (hr.trans h')

/-- From a hop block: the block itself, or below its target. -/
theorem rfrom_hopB {bl : Map Blob} {x z : Nat} {b : Blob} {t : Jmp} (hb : HoonMap.get bl x = some b)
    (hf : b.fin = Termin.hop t) (h : RFrom bl x z) : z = x ∨ RFrom bl t.there z := by
  by_cases hx : x = z
  · exact Or.inl hx.symm
  · obtain ⟨b', j, hb', hj, hr⟩ := rfrom_inv h hx
    rw [hb] at hb'; cases hb'
    rw [hf] at hj; simp only [getJmps, List.mem_singleton] at hj; subst hj; exact Or.inr hr

/-- From a block with no jumps: only the block itself. -/
theorem rfrom_noJ {bl : Map Blob} {x z : Nat} {b : Blob} (hb : HoonMap.get bl x = some b)
    (hj : getJmps b.fin = []) (h : RFrom bl x z) : z = x := by
  by_cases hx : x = z
  · exact hx.symm
  · obtain ⟨b', j, hb', hj', -⟩ := rfrom_inv h hx
    rw [hb] at hb'; cases hb'; rw [hj] at hj'; exact absurd hj' List.not_mem_nil

/-- **Paths of `g` whose end `a` does not reach** are paths of a state that agrees with `g` below
`g.bo` but at `a`. -/
theorem rfrom_liftTo {g : Comp.Gen Map} {bl' : Map Blob} {a : Nat} (hj : JmpLt g)
    (hag : ∀ x, x < g.bo → x ≠ a → HoonMap.get bl' x = HoonMap.get g.blocks x) :
    ∀ t z, RFrom g.blocks t z → t < g.bo → ¬ RFrom g.blocks a z → RFrom bl' t z := by
  intro t z h
  induction h with
  | refl => exact fun _ _ => RFrom.refl _
  | @step x z b j hb hj' hr ih =>
    intro hx hn
    have hxa : x ≠ a := fun e => hn (by rw [← e]; exact RFrom.step hb hj' hr)
    exact RFrom.step (by rw [hag x hx hxa]; exact hb) hj' (ih (hj _ _ _ hb hj') hn)

/-- **A state that only adds blocks** has the old paths from below `g.bo`, and no other. -/
theorem rfrom_add {g : Comp.Gen Map} {bl' : Map Blob} (hj : JmpLt g)
    (hag : ∀ x, x < g.bo → HoonMap.get bl' x = HoonMap.get g.blocks x) {t z : Nat} (ht : t < g.bo) :
    RFrom bl' t z ↔ RFrom g.blocks t z :=
  ⟨fun h => rfrom_oldLt (a := g.bo) hj (fun x hx _ => hag x hx) t z h ht
      fun h' => Nat.lt_irrefl _ (rfrom_lt hj h' ht),
   fun h => rfrom_lift (a := g.bo) hj (fun x hx _ => hag x hx) t z h ht
      fun h' => Nat.lt_irrefl _ (rfrom_lt hj h' ht)⟩

/-- A register at least `R` is safe at a label whose virtual parameters and parameters are below `R`. -/
theorem okAt_ge {bl : Map Blob} {V : Nat → List Nat} {R r z : Nat} (hV : ∀ p ∈ V z, p < R)
    (hb : ∀ bz, HoonMap.get bl z = some bz → ∀ p ∈ bz.par, p < R) (hr : R ≤ r) : OkAt bl V r z :=
  ⟨fun h => Nat.lt_irrefl _ (Nat.lt_of_lt_of_le (hV r h) hr),
   fun bz hbz h => Nat.lt_irrefl _ (Nat.lt_of_lt_of_le (hb bz hbz r h) hr)⟩

/-! ## `+mono-try-call` over the tries (the free path) -/

/-- **The fold of `+mono-try-call` over the tries keeps `DS`** and only adds blocks with no parameter
whose jumps leave only to `nxt` / `fail`. -/
theorem ds_tryFold {V : Nat → List Nat} (fail : Nat) (F : Nat → Nat × Nat × Need → CM Map Nat)
    (hF : ∀ nxt q r n, F nxt (q, r, n) = monoTryCall n nxt r fail) :
    ∀ (tries : List (Nat × Nat × Need)) (nxt : Nat) {g g' : Comp.Gen Map} {x : Nat},
    DS V g → (tries.foldlM F nxt : CM Map Nat) g = some (x, g') → nxt < g.bo → fail < g.bo →
    DS V g' ∧ Seg (fun t => t = nxt ∨ t = fail) (fun _ => False) g g' ∧ (x = nxt ∨ (g.bo ≤ x ∧ x < g'.bo))
  | [], nxt, g, g', x, h, e, hn, hf => by
    rw [List.foldlM_nil, pure_apply, Option.some.injEq, Prod.mk.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    exact ⟨h, Seg.onlyRe _ _ h.lab (OnlyRe.refl _), Or.inl rfl⟩
  | (q, r, n) :: rest, nxt, g, g', x, h, e, hn, hf => by
    rw [List.foldlM_cons] at e
    obtain ⟨y, g1, e1, e2⟩ := bind_some e
    rw [hF] at e1
    obtain ⟨D1, S1, y1⟩ := ds_monoTryLoop fail n r nxt h e1 hn hf
    have hy : y < g1.bo := by rcases y1 with rfl | ⟨-, h2⟩; exact Nat.lt_of_lt_of_le hn S1.bo; exact h2
    obtain ⟨D2, S2, x2⟩ := ds_tryFold fail F hF rest y D1 e2 hy (Nat.lt_of_lt_of_le hf S1.bo)
    refine ⟨D2, S1.trans S2 fun t ht => ?_, ?_⟩
    · rcases ht with rfl | rfl
      · rcases y1 with rfl | ⟨a1, a2⟩
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl ⟨a1, a2⟩
      · exact Or.inr (Or.inr rfl)
    · rcases x2 with rfl | ⟨a1, a2⟩
      · rcases y1 with rfl | ⟨a1, a2⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨a1, Nat.lt_of_lt_of_le a2 S2.bo⟩
      · exact Or.inr ⟨Nat.le_trans S1.bo a1, a2⟩

/-! ## What `fail` reaches -/

/-- **The region of `fail`** handed to `flag`: every label it reaches is new (at least `B`) with no
virtual parameter and no parameter, or reached from `last` and reaching neither `last` nor `head`. -/
def FailR (bl : Map Blob) (V : Nat → List Nat) (B : Nat) (s : SoftCall) (fail : Nat) : Prop :=
  ∀ z, RFrom bl fail z → (B ≤ z ∧ V z = [] ∧ ∀ bz, HoonMap.get bl z = some bz → bz.par = []) ∨
    (RFrom bl s.last z ∧ ¬ RFrom bl z s.last ∧ ¬ RFrom bl z s.head)

/-- `FailR` through a block `m` reached from `last` that goes on to `w`, where `w` reaches neither
`last` nor `head`. -/
theorem failR_of {bl : Map Blob} {V : Nat → List Nat} {B : Nat} {s : SoftCall} {fail m w : Nat}
    (hm : RFrom bl s.last m) (hmw : RFrom bl m w) (hm1 : ¬ RFrom bl m s.last) (hm2 : ¬ RFrom bl m s.head)
    (hw1 : ¬ RFrom bl w s.last) (hw2 : ¬ RFrom bl w s.head)
    (hz : ∀ z, RFrom bl fail z → (B ≤ z ∧ V z = [] ∧ ∀ bz, HoonMap.get bl z = some bz → bz.par = []) ∨
      z = m ∨ RFrom bl w z) : FailR bl V B s fail := fun z hr => by
  rcases hz z hr with a | rfl | a
  · exact Or.inl a
  · exact Or.inr ⟨hm, hm1, hm2⟩
  · exact Or.inr ⟨hm.trans (hmw.trans a), fun h => hw1 (a.trans h), fun h => hw2 (a.trans h)⟩

/-- **`flag` from `FailR`**: `ds_softFlag`'s three facts of `fail`. -/
theorem ds_softFlagR {V : Nat → List Nat} {s : SoftCall} {ops : List Pole} {tries : List (Nat × Nat × Need)}
    {ht lt : Jmp} {fail : Nat} {g g' : Comp.Gen Map} {f : Nat} (h : DS V g)
    (e : (softFlag s ops tries ht lt fail : CM Map Nat) g = some (f, g'))
    (hVn : ∀ z, g.bo ≤ z → V z = []) {hb : Blob} (hhb : HoonMap.get g.blocks s.head = some hb)
    (hbf : hb.fin = Termin.hop ht) {lb : Blob} (hlb : HoonMap.get g.blocks s.last = some lb)
    (hlf : lb.fin = Termin.hop lt) (hla : lt.args = []) (hne : s.head ≠ s.last)
    (hl : RFrom g.blocks s.head s.last) (htr : ∀ t ∈ tries, ∀ p ∈ flattenNeed t.2.2, p ∈ V s.head)
    {B : Nat} (hB : ∀ x, x = s.head ∨ x = s.last → x < B) (hf : fail < g.bo)
    (hR : FailR g.blocks V B s fail) : DS V g' :=
  ds_softFlag h e hVn hhb hbf hlb hlf hla hne hl htr hf
    (fun hr => by
      rcases hR _ hr with ⟨a, -⟩ | ⟨-, -, a⟩
      · exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le (hB _ (Or.inl rfl)) a)
      · exact a (RFrom.refl _))
    (fun hr => by
      rcases hR _ hr with ⟨a, -⟩ | ⟨-, a, -⟩
      · exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le (hB _ (Or.inr rfl)) a)
      · exact a (RFrom.refl _))
    (fun z hr => by
      rcases hR z hr with ⟨-, a, b⟩ | ⟨a, -, -⟩
      · exact Or.inr ⟨a, b⟩
      · exact Or.inl a)

/-! ## The entry's own labels -/

/-- **The labels of a call or `%mean`** (kin 0, 2): `last` hops to `plain`, `plain` to `out`; with
`head` reaching `last` and no cycle, `out` reaches none of `head`, `last`, `plain`, and the three are
distinct. -/
structure PlainR (bl : Map Blob) (s : SoftCall) : Prop where
  nOp : ¬ RFrom bl s.out s.plain
  nOl : ¬ RFrom bl s.out s.last
  nOh : ¬ RFrom bl s.out s.head
  nPl : ¬ RFrom bl s.plain s.last
  hp : s.head ≠ s.plain
  lp : s.last ≠ s.plain

theorem plainR_of {bl : Map Blob} {s : SoftCall} (nc : NoCyc bl) (hl : RFrom bl s.head s.last)
    {lb : Blob} {lt : Jmp} (hlb : HoonMap.get bl s.last = some lb) (hlf : lb.fin = Termin.hop lt)
    (hlt : lt.there = s.plain) {pb : Blob} {pt : Jmp} (hpb : HoonMap.get bl s.plain = some pb)
    (hpf : pb.fin = Termin.hop pt) (hpt : pt.there = s.out) : PlainR bl s := by
  have nOp : ¬ RFrom bl s.out s.plain := fun h =>
    nc _ _ pt hpb (by rw [hpf]; exact List.mem_singleton_self _) (by rw [hpt]; exact h)
  have nPl : ¬ RFrom bl s.plain s.last := fun h =>
    nc _ _ lt hlb (by rw [hlf]; exact List.mem_singleton_self _) (by rw [hlt]; exact h)
  have lpl : RFrom bl s.last s.plain := by
    rw [← hlt]; exact RFrom.one hlb (by rw [hlf]; exact List.mem_singleton_self _)
  exact ⟨nOp, fun h => nOp (h.trans lpl), fun h => nOp (h.trans (hl.trans lpl)),
    nPl, fun e => nPl (by rw [← e]; exact hl), fun e => nPl (by rw [e]; exact RFrom.refl _)⟩

#check @rfrom_liftTo
#check @rfrom_add
#check @ds_tryFold
#check @failR_of
#check @ds_softFlagR
#check @plainR_of

/-! ## One `+soft-emit` -/

theorem emit_facts {g g' : Comp.Gen Map} {b : Blob} {n : Nat} (hd : g.drop = false)
    (e : (Comp.emit b : CM Map Nat) g = some (n, g')) :
    n = g.bo ∧ g'.bo = g.bo + 1 ∧ g'.re = g.re ∧ g'.drop = false ∧ HoonMap.get g'.blocks g.bo = some b ∧
      ∀ x, x ≠ g.bo → HoonMap.get g'.blocks x = HoonMap.get g.blocks x := by
  obtain ⟨rfl, rfl⟩ := emit_eq e hd
  exact ⟨rfl, rfl, rfl, hd, by show HoonMap.get (HoonMap.put g.blocks g.bo b) g.bo = _; rw [HoonMap.get_put, if_pos rfl],
    fun x hx => by show HoonMap.get (HoonMap.put g.blocks g.bo b) x = _; rw [HoonMap.get_put, if_neg hx]⟩

theorem emir_facts {g g' : Comp.Gen Map} {a : Nat} {b : Blob} {u : Unit} (hd : g.drop = false)
    (e : (Comp.emir a b : CM Map Unit) g = some (u, g')) :
    g'.bo = g.bo ∧ g'.re = g.re ∧ g'.drop = false ∧ HoonMap.get g'.blocks a = some b ∧
      ∀ x, x ≠ a → HoonMap.get g'.blocks x = HoonMap.get g.blocks x := by
  simp only [Comp.emir, hd, Bool.false_eq_true, if_false, Option.some.injEq, Prod.mk.injEq] at e
  obtain ⟨-, rfl⟩ := e
  exact ⟨rfl, rfl, rfl, by show HoonMap.get (HoonMap.put g.blocks a b) a = _; rw [HoonMap.get_put, if_pos rfl],
    fun x hx => by show HoonMap.get (HoonMap.put g.blocks a b) x = _; rw [HoonMap.get_put, if_neg hx]⟩

/-- Paths through a block re-ended with the same end are the old paths (one direction). -/
theorem rfrom_sameFin {bl bl' : Map Blob} {a : Nat} {b b' : Blob}
    (hag : ∀ x, x ≠ a → HoonMap.get bl' x = HoonMap.get bl x) (ha : HoonMap.get bl a = some b)
    (ha' : HoonMap.get bl' a = some b') (hf : b'.fin = b.fin) : ∀ x z, RFrom bl' x z → RFrom bl x z := by
  intro x z h
  induction h with
  | refl => exact RFrom.refl _
  | @step y z by' j hb hj _ ih =>
    by_cases hy : y = a
    · subst hy; rw [ha'] at hb; cases hb
      exact RFrom.step ha (by rw [← hf]; exact hj) ih
    · rw [hag y hy] at hb; exact RFrom.step hb hj ih

/-- **The `%mean` premise on `rub`** (C5 7.1, in the pre-state form; EXECUTED by
`checks/Ska/DownParDistCheck.lean`, where no `%mean` call has tries): at a `%mean` call with tries, the
register `+soft-cons` answers is below `re` after it, and when it is old (below `re` where `+soft-emit`
starts) it is safe below `out`. -/
def MeanRub (V : Nat → List Nat) (g : Comp.Gen Map) (s : SoftCall) : Prop :=
  s.kin = 2 → ∀ x g1, (softCutsM (softAxes s.ned 1 []) s.sur s.b.less s.req ([], []) : CM Map _) g = some (x, g1) →
    ¬ softTriesP x.2 = [] → ∀ kon rub g5,
      (softConsM (x.2.map fun (q, r, _) => (q, r)).reverse s.ned 1 s.b.less : CM Map _) g1 = some ((kon, rub), g5) →
      rub < g5.re ∧ (rub < g.re → ∀ z, RFrom g.blocks s.out z → OkAt g.blocks V rub z)

/-- **What `+soft-emit` of a call with a `req` asks of the state where it starts** (not run facts):
`head ≠ last` (EXECUTED, `DownParDistCheck`), `head` reaches `last` (C4's `hl`, EXECUTED,
`DownParEmitCheck`), and `MeanRub`. -/
structure EmitPre (V : Nat → List Nat) (g : Comp.Gen Map) (s : SoftCall) : Prop where
  ne : s.req ≠ [] → s.head ≠ s.last
  hl : s.req ≠ [] → RFrom g.blocks s.head s.last
  rub : MeanRub V g s

#check @MeanRub
#check @EmitPre

/-- **One `+soft-emit` keeps `DS`** (C5 3.2, the four paths): at no tries the head re-ended with its
own end (`DS.emirKeep`); with tries, `%call` / `%tail` make `pes` (kin 0: the merge, `plain` re-ended
into it, the pes block; kin 1: a jump out) and `fail`, then the flag path (`ds_softFlagR`) or the free
path (`ds_tryFold`, `head` kept, `last` re-ended to the first try); `%mean` makes `join` and `fail`,
re-ends `plain` into `join`, takes the flag path, copies the epilogue's end twice and re-ends it to the
flag test.  Premises: `DS`, `SoftEnt`, `EmitPre`, no virtual parameter at a new label, the req needs'
registers virtual parameters at `head`, and the epilogue apart from `head`, `last`, `plain`. -/
theorem ds_softEmit {V : Nat → List Nat} {g g' : Comp.Gen Map} {o : Nat} {s : SoftCall} {u : Unit}
    (h : DS V g) (E : SoftEnt g s) (P : EmitPre V g s) (hVn : ∀ z, g.bo ≤ z → V z = [])
    (hreq : ∀ p ∈ s.req, ∀ y ∈ flattenNeed p.2, y ∈ V s.head)
    (hep : s.kin = 2 → ∀ a body, s.aux = some (a, body) → a ≠ s.head ∧ a ≠ s.last ∧ a ≠ s.plain)
    (e : (softEmit o s : CM Map Unit) g = some (u, g')) : DS V g' := by
  unfold softEmit at e
  split at e
  · simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at e
    obtain ⟨-, rfl⟩ := e; exact h
  rename_i hr0
  obtain ⟨⟨opsC, topsC⟩, g1, e1, k1⟩ := bind_some e
  have D1 := h.orm (orm_softCutsM _ _ _ _ _) e1
  have E1 : g1.blocks = g.blocks ∧ g1.bo = g.bo ∧ g.re ≤ g1.re := by
    obtain ⟨k, rfl, hk⟩ := (orm_softCutsM _ _ _ _ _).q _ _ _ e1; exact ⟨rfl, rfl, hk⟩
  obtain ⟨⟨hed, ht⟩, g2, e2, k2⟩ := bind_some k1
  obtain ⟨rfl, hh1, hhp, hhf, hha⟩ := hopOf_eq e2
  have hjh : ∀ J ∈ getJmps hed.fin, J.args = [] := fun J hJ => by
    rw [hhf] at hJ; simp only [getJmps, List.mem_singleton] at hJ; subst hJ; exact hha
  try dsimp only at k2
  split at k2
  · exact D1.emirKeep hh1 hjh k2
  rename_i htne
  obtain ⟨⟨x3, lt⟩, g3, e3, k3⟩ := bind_some k2
  obtain ⟨rfl, hl1, hlp, hlf, hla⟩ := hopOf_eq e3
  obtain ⟨⟨kon, rub⟩, g4, e4, k4⟩ := bind_some k3
  have D4 := D1.orm (orm_softConsM _ _ _ _) e4
  have E4 : g4.blocks = g.blocks ∧ g4.bo = g.bo ∧ g.re ≤ g4.re := by
    obtain ⟨k, rfl, hk⟩ := (orm_softConsM _ _ _ _).q _ _ _ e4; exact ⟨E1.1, E1.2.1, Nat.le_trans E1.2.2 hk⟩
  obtain ⟨E4b, E4o, E4r⟩ := E4
  have hne := P.ne hr0
  have hl : RFrom g.blocks s.head s.last := P.hl hr0
  have hhg : HoonMap.get g.blocks s.head = some hed := E1.1 ▸ hh1
  have hlg : HoonMap.get g.blocks s.last = some x3 := E1.1 ▸ hl1
  have htr : ∀ t ∈ softTriesP topsC, ∀ p ∈ flattenNeed t.2.2, p ∈ V s.head := fun t ht p hp => by
    obtain ⟨q, hq, hy⟩ := softTries_mem e1 t ht p hp; exact hreq q hq p hy
  have hjl : ∀ x, x = s.head ∨ x = s.last → x < g.bo := fun x hx => by
    rcases hx with rfl | rfl
    · exact h.lab _ _ hhg
    · exact h.lab _ _ hlg
  have hlt : lt.there < g.bo := h.jl _ _ _ hlg (by rw [hlf]; exact List.mem_singleton_self _)
  have PR : s.kin = 0 ∨ s.kin = 2 → PlainR g.blocks s ∧ ∃ pb pt, HoonMap.get g.blocks s.plain = some pb ∧
      pb.fin = Termin.hop pt ∧ pt.there = s.out ∧ lt.there = s.plain := fun hk => by
    obtain ⟨b, t, hb, hf, htp⟩ := E.last hk
    rw [hlg] at hb; cases hb
    rw [hlf] at hf; cases hf
    have hpo : ∃ pb pt, HoonMap.get g.blocks s.plain = some pb ∧ pb.fin = Termin.hop pt ∧ pt.there = s.out := by
      rcases hk with hk | hk
      · obtain ⟨b, hb, -, hf⟩ := E.plain0 hk; exact ⟨b, _, hb, hf, rfl⟩
      · exact E.plain2 hk
    obtain ⟨pb, pt, hpb, hpf, hpt⟩ := hpo
    exact ⟨plainR_of h.nc hl hlg hlf htp hpb hpf hpt, pb, pt, hpb, hpf, hpt, htp⟩
  try dsimp only at k4
  split at k4
  · rename_i hk2
    obtain ⟨PRg, pb, pt, hpb, hpf, hpt, hltp⟩ := PR (Or.inr hk2)
    unfold softEmitMean at k4
    rcases haux : s.aux with _ | ⟨epil, body⟩
    · rw [haux] at k4; simp [crashM] at k4
    rw [haux] at k4
    try dsimp only at k4
    obtain ⟨rum, g5, e5, k5⟩ := bind_some k4
    obtain ⟨join, g6, e6, k6⟩ := bind_some k5
    obtain ⟨fail, g7, e7, k7⟩ := bind_some k6
    obtain ⟨pla, g7', e7', k8⟩ := bind_some k7
    obtain ⟨hg7, hpla⟩ := blobAt_eq e7'
    subst g7'
    try dsimp only at k8
    split at k8
    · cases k8
    rename_i hchk
    obtain ⟨u8, g8, e8, k9⟩ := bind_some k8
    obtain ⟨f9, g9, e9, k10⟩ := bind_some k9
    obtain ⟨epi, g9', e9', k11⟩ := bind_some k10
    obtain ⟨hg9, hepi⟩ := blobAt_eq e9'
    subst g9'
    try dsimp only at k11
    split at k11
    · cases k11
    rename_i hchk2
    obtain ⟨epa, g10, e10, k12⟩ := bind_some k11
    obtain ⟨epb, g11, e11, e12⟩ := bind_some k12
    obtain ⟨hrub1, hrub2⟩ := P.rub hk2 _ _ e1 htne _ _ _ e4
    have hout : s.out < g.bo := by
      rw [← hpt]; exact h.jl _ _ _ hpb (by rw [hpf]; exact List.mem_singleton_self _)
    have hpl : s.plain < g.bo := h.lab _ _ hpb
    have R5 : rum = g4.re ∧ g5.blocks = g4.blocks ∧ g5.bo = g4.bo ∧ g5.re = g4.re + 1 := by
      obtain ⟨rfl, rfl⟩ := re_eq e5; exact ⟨rfl, rfl, rfl, rfl⟩
    obtain ⟨rfl, R5b, R5o, R5r⟩ := R5
    have D5 : DS V g5 := D4.orm ORM.re' e5
    obtain ⟨rfl, bj, rj, dj, gj, oj⟩ := emit_facts D5.drop e6
    have D6 : DS V g6 := D5.emit e6
      (fun J hJ => by simp only [getJmps, List.mem_singleton] at hJ; subst hJ; show s.out < g5.bo; omega)
      (fun r hr => by simp only [List.mem_singleton] at hr; subst hr; omega)
      (fun J hJ r hr => by simp only [getJmps, List.mem_singleton] at hJ; subst hJ; simp [jmp0] at hr)
      (fun J hJ => safeV_nil fun r hr => by
        simp only [getJmps, List.mem_singleton] at hJ; subst hJ; simp [jmp0] at hr)
    have ag6 : ∀ x, x < g.bo → HoonMap.get g6.blocks x = HoonMap.get g.blocks x := fun x hx => by
      rw [oj x (by omega), R5b, E4b]
    have hjz : ∀ z, RFrom g6.blocks g5.bo z → z = g5.bo ∨ RFrom g.blocks s.out z := fun z hz => by
      rcases rfrom_hopB gj rfl hz with a | a
      · exact Or.inl a
      · exact Or.inr ((rfrom_add h.jl ag6 hout).mp a)
    obtain ⟨rfl, bf, rf, df, gf, of⟩ := emit_facts D6.drop e7
    have D7 : DS V g7 := D6.emit e7
      (fun J hJ => by simp only [getJmps, List.mem_singleton] at hJ; subst hJ; show g5.bo < g6.bo; omega)
      (fun r hr => by simp at hr)
      (fun J hJ r hr => by simp only [getJmps, List.mem_singleton] at hJ; subst hJ; simp at hr; subst hr; omega)
      (fun J hJ r hr z hz => by
        simp only [getJmps, List.mem_singleton] at hJ; subst hJ; simp at hr; subst hr
        rcases hjz z hz with rfl | a
        · exact ⟨by rw [hVn _ (by omega)]; exact List.not_mem_nil, fun bz hbz => by
            rw [gj] at hbz; cases hbz; simp; omega⟩
        · have hz' := rfrom_lt h.jl a hout
          by_cases hro : r < g.re
          · obtain ⟨o1, o2⟩ := hrub2 hro z a
            exact ⟨o1, fun bz hbz => o2 bz (by rw [← ag6 z hz']; exact hbz)⟩
          · exact okAt_ge (R := g.re) (fun p hp => h.vlt _ _ hp)
              (fun bz hbz p hp => by rw [ag6 z hz'] at hbz; exact h.par _ _ hbz p hp) (by omega))
    have ag7 : ∀ x, x < g.bo → HoonMap.get g7.blocks x = HoonMap.get g.blocks x := fun x hx => by
      rw [of x (by omega), ag6 x hx]
    rw [ag7 _ hpl, hpb] at hpla
    cases hpla
    obtain ⟨b8, r8, d8, gp8, op8⟩ := emir_facts D7.drop e8
    have gj7 := (of _ (by omega)).trans gj
    have hjz7 : ∀ z, RFrom g7.blocks g5.bo z → z = g5.bo ∨ RFrom g.blocks s.out z := fun z hz => by
      rcases rfrom_hopB gj7 rfl hz with a | a
      · exact Or.inl a
      · exact Or.inr ((rfrom_add h.jl ag7 hout).mp a)
    have D8 : DS V g8 := D7.emir (Q := fun p => p = g4.re) e8 (by omega) rfl
      (fun J hJ => by simp only [getJmps, List.mem_singleton] at hJ; subst hJ; show g5.bo < g7.bo; omega)
      (fun J hJ r hr => by simp only [getJmps, List.mem_singleton] at hJ; subst hJ; simp at hr)
      (fun J hJ hr => by
        simp only [getJmps, List.mem_singleton] at hJ; subst hJ
        rcases hjz7 _ hr with a | a
        · omega
        · exact PRg.nOp a)
      (fun J hJ r hr => by simp only [getJmps, List.mem_singleton] at hJ; subst hJ; simp at hr)
      (fun J hJ z hz => by
        simp only [getJmps, List.mem_singleton] at hJ; subst hJ
        rcases hjz7 z hz with rfl | a
        · exact Or.inr ⟨hVn _ (by omega), fun bz hbz p hp => by
            rw [gj7] at hbz; cases hbz; simp at hp; exact Or.inr hp⟩
        · exact Or.inl (RFrom.step (b := pb) (j := pt) (by rw [ag7 _ hpl]; exact hpb)
            (by rw [hpf]; exact List.mem_singleton_self _) (by rw [hpt]; exact (rfrom_add h.jl ag7 hout).mpr a)))
      (fun y by' j r hy hj _ hr hq => by
        subst hq
        by_cases hyf : y = g6.bo
        · subst hyf; rw [gf] at hy; cases hy
          simp only [getJmps, List.mem_singleton] at hj; subst hj; simp at hr; omega
        by_cases hyj : y = g5.bo
        · subst hyj; rw [gj7] at hy; cases hy
          simp only [getJmps, List.mem_singleton] at hj; subst hj; simp [jmp0] at hr
        rw [of y hyf, oj y hyj, R5b, E4b] at hy
        have := h.arg _ _ _ _ hy hj hr; omega)
    have ag8 : ∀ x, x < g.bo → x ≠ s.plain → HoonMap.get g8.blocks x = HoonMap.get g.blocks x :=
      fun x hx hxp => by rw [op8 x hxp, ag7 x hx]
    have hhg8 : HoonMap.get g8.blocks s.head = some hed := by
      rw [ag8 _ (hjl _ (Or.inl rfl)) PRg.hp]; exact hhg
    have hlg8 : HoonMap.get g8.blocks s.last = some x3 := by
      rw [ag8 _ (hjl _ (Or.inr rfl)) PRg.lp]; exact hlg
    have oz : ∀ z, RFrom g8.blocks s.out z → RFrom g.blocks s.out z := fun z a =>
      rfrom_oldLt (a := s.plain) h.jl ag8 _ _ a hout PRg.nOp
    have gj8 := (op8 _ (by omega)).trans gj7
    have gf8 := (op8 _ (by omega)).trans gf
    have hjz8 : ∀ z, RFrom g8.blocks g5.bo z → z = g5.bo ∨ RFrom g.blocks s.out z := fun z hz => by
      rcases rfrom_hopB gj8 rfl hz with a | a
      · exact Or.inl a
      · exact Or.inr (oz _ a)
    have R8 : FailR g8.blocks V g.bo s g6.bo := by
      refine failR_of (m := g5.bo) (w := s.out) ?_ (RFrom.one gj8 (List.mem_singleton_self _)) ?_ ?_ ?_ ?_ ?_
      · refine RFrom.step hlg8 (j := lt) (by rw [hlf]; exact List.mem_singleton_self _) ?_
        rw [hltp]; exact RFrom.one gp8 (List.mem_singleton_self _)
      · intro a; rcases hjz8 _ a with e | a
        · have := hjl _ (Or.inr rfl); omega
        · exact PRg.nOl a
      · intro a; rcases hjz8 _ a with e | a
        · have := hjl _ (Or.inl rfl); omega
        · exact PRg.nOh a
      · exact fun a => PRg.nOl (oz _ a)
      · exact fun a => PRg.nOh (oz _ a)
      · intro z hz
        rcases rfrom_hopB gf8 rfl hz with rfl | hz
        · exact Or.inl ⟨by omega, hVn _ (by omega), fun bz hbz => by rw [gf8] at hbz; cases hbz; rfl⟩
        rcases rfrom_hopB gj8 rfl hz with rfl | hz
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr hz)
    have D9 : DS V g9 := ds_softFlagR D8 e9 (fun z hz => hVn z (by omega)) hhg8 hhf hlg8 hlf hla hne
      (rfrom_liftTo (a := s.plain) h.jl ag8 _ _ hl (hjl _ (Or.inl rfl)) PRg.nPl) htr hjl (by omega) R8
    have b9 := ((up_softFlag _ _ _ _ _ _).up _ _ _ e9).bo
    have ep0 : epi.par = [] := by
      by_cases hc : epi.par = []
      · exact hc
      · exact absurd (Or.inl hc) hchk2
    have hep9 : epil < g9.bo := D9.lab _ _ hepi
    obtain ⟨rfl, ba, ra, da, ga, oa⟩ := emit_facts D9.drop e10
    have D10 : DS V g10 := D9.emit e10 (fun J hJ => D9.jl _ _ _ hepi hJ) (D9.par _ _ hepi)
      (fun J hJ r hr => D9.arg _ _ _ _ hepi hJ hr) (fun J hJ => D9.dpv _ _ _ hepi hJ)
    obtain ⟨rfl, bb, rb, db, gb, ob⟩ := emit_facts D10.drop e11
    have D11 : DS V g11 := D10.emit e11 (fun J hJ => by have := D9.jl _ _ _ hepi hJ; omega)
      (fun r hr => by simp at hr)
      (fun J hJ r hr => by have := D9.arg _ _ _ _ hepi hJ hr; omega) (fun J hJ => D10.dpv _ _ _ ga hJ)
    have ge11 : HoonMap.get g11.blocks epil = some epi := by
      rw [ob _ (by omega), oa _ (by omega)]; exact hepi
    have ga11 := (ob _ (by omega)).trans ga
    have cz : ∀ c z, (c = g9.bo ∨ c = g10.bo) → RFrom g11.blocks c z →
        z = c ∨ ∃ J ∈ getJmps epi.fin, RFrom g11.blocks J.there z := by
      intro c z hc hz
      by_cases hcz : c = z
      · exact Or.inl hcz.symm
      obtain ⟨b', j, hb', hj, hr⟩ := rfrom_inv hz hcz
      rcases hc with rfl | rfl
      · rw [ga11] at hb'; cases hb'; exact Or.inr ⟨j, hj, hr⟩
      · rw [gb] at hb'; cases hb'; exact Or.inr ⟨j, hj, hr⟩
    refine D11.emir (Q := fun _ => False) e12 (by omega) rfl
      (fun J hJ => by
        simp only [getJmps, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hJ
        rcases hJ with rfl | rfl <;> (simp only [jmp0]; omega))
      (fun J hJ r hr => by
        simp only [getJmps, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hJ
        rcases hJ with rfl | rfl <;> simp [jmp0] at hr)
      (fun J hJ hr => by
        simp only [getJmps, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hJ
        have hc : J.there = g9.bo ∨ J.there = g10.bo := by rcases hJ with rfl | rfl <;> simp [jmp0]
        rcases cz _ _ hc hr with e | ⟨J', hJ', a⟩
        · rcases hc with c | c <;> omega
        · have a9 := (rfrom_add D9.jl (fun x hx => by rw [ob _ (by omega), oa _ (by omega)])
            (D9.jl _ _ _ hepi hJ')).mp a
          exact D9.nc _ _ _ hepi hJ' a9)
      (fun J hJ r hr => by
        simp only [getJmps, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hJ
        rcases hJ with rfl | rfl <;> simp [jmp0] at hr)
      (fun J hJ z hz => by
        simp only [getJmps, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hJ
        have hc : J.there = g9.bo ∨ J.there = g10.bo := by rcases hJ with rfl | rfl <;> simp [jmp0]
        rcases cz _ _ hc hz with rfl | ⟨J', hJ', a⟩
        · refine Or.inr ⟨hVn _ (by rcases hc with c | c <;> omega), fun bz hbz p hp => ?_⟩
          rcases hc with c | c
          · rw [c, ga11] at hbz; cases hbz; rw [ep0] at hp; exact absurd hp List.not_mem_nil
          · rw [c, gb] at hbz; cases hbz; exact absurd hp List.not_mem_nil
        · exact Or.inl (RFrom.step ge11 hJ' a))
      (fun _ _ _ _ _ _ _ _ h => h)
  · rename_i hk2
    obtain ⟨pes, g5, e5, k14⟩ := bind_some k4
    obtain ⟨fail, g6, e6, k15⟩ := bind_some k14
    obtain ⟨gg, g7, e7, k16⟩ := bind_some k15
    rw [get_apply, Option.some.injEq, Prod.mk.injEq] at e7
    obtain ⟨rfl, rfl⟩ := e7
    have PES : DS V g6 ∧ g.bo ≤ g6.bo ∧
        (∀ x, x < g.bo → (s.kin = 0 → x ≠ s.plain) → HoonMap.get g6.blocks x = HoonMap.get g.blocks x) ∧
        fail < g6.bo ∧ RFrom g6.blocks s.head s.last ∧ FailR g6.blocks V g.bo s fail := by
      split at e5
      · rename_i hk1
        obtain ⟨rfl, b5, r5, d5, gp5, op5⟩ := emit_facts D4.drop e5
        have D5 := D4.emit0 e5 rfl (fun J hJ => by rw [getJmps_jumpOpR] at hJ; exact absurd hJ List.not_mem_nil)
        obtain ⟨rfl, b6, r6, d6, gp6, op6⟩ := emit_facts d5 e6
        have D6 := D5.emit0 e6 rfl (fun J hJ => by
          simp only [getJmps, List.mem_singleton] at hJ; subst hJ; exact ⟨by show g4.bo < g5.bo; omega, rfl⟩)
        have ag : ∀ x, x < g.bo → HoonMap.get g6.blocks x = HoonMap.get g.blocks x := fun x hx => by
          rw [op6 x (by omega), op5 x (by omega), E4b]
        refine ⟨D6, by omega, fun x hx _ => ag x hx, by omega, (rfrom_add h.jl ag (hjl _ (Or.inl rfl))).mpr hl, ?_⟩
        intro z hz
        rcases rfrom_hopB gp6 rfl hz with rfl | hz
        · exact Or.inl ⟨by omega, hVn _ (by omega), fun bz hbz => by rw [gp6] at hbz; cases hbz; rfl⟩
        · have gp5' := (op6 _ (by omega)).trans gp5
          rcases rfrom_noJ gp5' (getJmps_jumpOpR _ _ _ _) hz with rfl
          exact Or.inl ⟨by omega, hVn _ (by omega), fun bz hbz => by rw [gp5'] at hbz; cases hbz; rfl⟩
      split at e5
      rotate_left
      · cases e5
      rename_i hk1 hk0
      obtain ⟨PRg, pb, pt, hpb, hpf, hpt, hltp⟩ := PR (Or.inl hk0)
      obtain ⟨b0, hb0, hp0, hf0⟩ := E.plain0 hk0
      obtain ⟨proOpt, h1', f1, m1⟩ := bind_some e5
      obtain ⟨proPes, h2', f2, m2⟩ := bind_some m1
      obtain ⟨merged, h3', f3, m3⟩ := bind_some m2
      obtain ⟨merge, h4', f4, m4⟩ := bind_some m3
      obtain ⟨u5, h5', f5, m5⟩ := bind_some m4
      have R3 : proOpt = g4.re ∧ proPes = g4.re + 1 ∧ merged = g4.re + 2 ∧ h3'.blocks = g4.blocks ∧
          h3'.bo = g4.bo ∧ h3'.re = g4.re + 3 := by
        obtain ⟨rfl, rfl⟩ := re_eq f1; obtain ⟨rfl, rfl⟩ := re_eq f2; obtain ⟨rfl, rfl⟩ := re_eq f3
        exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
      obtain ⟨rfl, rfl, rfl, R3b, R3o, R3r⟩ := R3
      have D3 : DS V h3' := ((D4.orm ORM.re' f1).orm ORM.re' f2).orm ORM.re' f3
      have hout : s.out < g.bo := h.jl _ _ _ hb0 (by rw [hf0]; exact List.mem_singleton_self _)
      have hpl : s.plain < g.bo := h.lab _ _ hb0
      obtain ⟨rfl, bm, rm, dm, gm, om⟩ := emit_facts D3.drop f4
      have D4' : DS V h4' := D3.emit f4
        (fun J hJ => by simp only [getJmps, List.mem_singleton] at hJ; subst hJ; show s.out < h3'.bo; omega)
        (fun r hr => by simp only [List.mem_singleton] at hr; subst hr; omega)
        (fun J hJ r hr => by simp only [getJmps, List.mem_singleton] at hJ; subst hJ; simp [jmp0] at hr)
        (fun J hJ => safeV_nil fun r hr => by
          simp only [getJmps, List.mem_singleton] at hJ; subst hJ; simp [jmp0] at hr)
      have hag4' : ∀ x, x < g.bo → HoonMap.get h4'.blocks x = HoonMap.get g.blocks x := fun x hx => by
        rw [om x (by omega), R3b, E4b]
      have hmz : ∀ z, RFrom h4'.blocks h3'.bo z → z = h3'.bo ∨ RFrom g.blocks s.out z := fun z hz => by
        rcases rfrom_hopB gm rfl hz with a | a
        · exact Or.inl a
        · exact Or.inr ((rfrom_add h.jl hag4' hout).mp a)
      obtain ⟨bp, rp, dp, gpp, op⟩ := emir_facts dm f5
      have D5' : DS V h5' := D4'.emir (Q := fun p => p = g4.re + 2) f5 (by omega) rfl
        (fun J hJ => by simp only [getJmps, List.mem_singleton] at hJ; subst hJ; show h3'.bo < h4'.bo; omega)
        (fun J hJ r hr => by simp only [getJmps, List.mem_singleton] at hJ; subst hJ; simp at hr; subst hr; omega)
        (fun J hJ hr => by
          simp only [getJmps, List.mem_singleton] at hJ; subst hJ
          rcases hmz _ hr with a | a
          · omega
          · exact PRg.nOp a)
        (fun J hJ r hr => by
          simp only [getJmps, List.mem_singleton] at hJ; subst hJ; simp at hr; subst hr
          refine ⟨fun hv => Nat.lt_irrefl _ (D4.vlt _ _ hv), fun J' hJ' z hz => ?_⟩
          simp only [getJmps, List.mem_singleton] at hJ'; subst hJ'
          rcases hmz z hz with rfl | a
          · exact ⟨by rw [hVn _ (by omega)]; exact List.not_mem_nil, fun bz hbz => by
              rw [gm] at hbz; cases hbz; simp⟩
          · have hz' := rfrom_lt h.jl a hout
            exact okAt_ge (R := g4.re) (fun p hp => D4.vlt _ _ hp)
              (fun bz hbz p hp => by rw [hag4' z hz'] at hbz; exact Nat.lt_of_lt_of_le (h.par _ _ hbz p hp) E4r)
              (Nat.le_refl _))
        (fun J hJ z hz => by
          simp only [getJmps, List.mem_singleton] at hJ; subst hJ
          rcases hmz z hz with rfl | a
          · exact Or.inr ⟨hVn _ (by omega), fun bz hbz p hp => by
              rw [gm] at hbz; cases hbz; simp at hp; exact Or.inr hp⟩
          · exact Or.inl (RFrom.step (j := jmp0 s.out) (by rw [hag4' _ hpl]; exact hb0)
              (by rw [hf0]; exact List.mem_singleton_self _) ((rfrom_add h.jl hag4' hout).mpr a)))
        (fun y by' j r hy hj _ hr hq => by
          subst hq
          by_cases hym : y = h3'.bo
          · subst hym; rw [gm] at hy; cases hy
            simp only [getJmps, List.mem_singleton] at hj; subst hj; simp [jmp0] at hr
          · rw [om y hym, R3b, E4b] at hy
            have := h.arg _ _ _ _ hy hj hr; omega)
      obtain ⟨rfl, bs, rs, ds, gs, os⟩ := emit_facts dp m5
      have D5 : DS V g5 := D5'.emit m5
        (fun J hJ => by simp only [getJmps, List.mem_singleton] at hJ; subst hJ; show h3'.bo < h5'.bo; omega)
        (fun r hr => by simp at hr)
        (fun J hJ r hr => by simp only [getJmps, List.mem_singleton] at hJ; subst hJ; simp at hr; subst hr; omega)
        (fun J hJ r hr z hz => by
          simp only [getJmps, List.mem_singleton] at hJ; subst hJ; simp at hr; subst hr
          have gm5 := (op _ (by omega)).trans gm
          rcases rfrom_hopB gm5 rfl hz with rfl | a
          · exact ⟨by rw [hVn _ (by omega)]; exact List.not_mem_nil, fun bz hbz => by
              rw [gm5] at hbz; cases hbz; simp⟩
          · have a' := rfrom_oldLt (g := g) (a := s.plain) h.jl (fun x hx hxp => by rw [op x hxp, hag4' x hx])
              _ _ a hout PRg.nOp
            have hz' := rfrom_lt h.jl a' hout
            have hzp : z ≠ s.plain := fun e => PRg.nOp (e ▸ a')
            exact okAt_ge (R := g4.re) (fun p hp => D4.vlt _ _ hp)
              (fun bz hbz p hp => by
                rw [op z hzp, hag4' z hz'] at hbz; exact Nat.lt_of_lt_of_le (h.par _ _ hbz p hp) E4r)
              (by omega))
      obtain ⟨rfl, b6, r6, d6, gf, of⟩ := emit_facts ds e6
      have D6 := D5.emit0 e6 rfl (fun J hJ => by
        simp only [getJmps, List.mem_singleton] at hJ; subst hJ; exact ⟨by show h5'.bo < g5.bo; omega, rfl⟩)
      have ag6 : ∀ x, x < g.bo → x ≠ s.plain → HoonMap.get g6.blocks x = HoonMap.get g.blocks x :=
        fun x hx hxp => by rw [of x (by omega), os x (by omega), op x hxp, hag4' x hx]
      have oz : ∀ z, RFrom g6.blocks s.out z → RFrom g.blocks s.out z := fun z a =>
        rfrom_oldLt (a := s.plain) h.jl ag6 _ _ a hout PRg.nOp
      have gm6 := (of _ (by omega)).trans ((os _ (by omega)).trans ((op _ (by omega)).trans gm))
      have gp6 := (of _ (by omega)).trans ((os _ (by omega)).trans gpp)
      have gs6 := (of _ (by omega)).trans gs
      have gl6 : HoonMap.get g6.blocks s.last = some x3 := by
        rw [ag6 _ (hjl _ (Or.inr rfl)) PRg.lp]; exact hlg
      refine ⟨D6, by omega, fun x hx hk => ag6 x hx (hk hk0), by omega,
        rfrom_liftTo (a := s.plain) h.jl ag6 _ _ hl (hjl _ (Or.inl rfl)) PRg.nPl, ?_⟩
      have hmz6 : ∀ z, RFrom g6.blocks h3'.bo z → z = h3'.bo ∨ RFrom g.blocks s.out z := fun z hz => by
        rcases rfrom_hopB gm6 rfl hz with a | a
        · exact Or.inl a
        · exact Or.inr (oz _ a)
      refine failR_of (m := h3'.bo) (w := s.out) ?_ (RFrom.one gm6 (List.mem_singleton_self _)) ?_ ?_ ?_ ?_ ?_
      · refine RFrom.step gl6 (j := lt) (by rw [hlf]; exact List.mem_singleton_self _) ?_
        rw [hltp]; exact RFrom.one gp6 (List.mem_singleton_self _)
      · intro a; rcases hmz6 _ a with e | a
        · have := hjl _ (Or.inr rfl); omega
        · exact PRg.nOl a
      · intro a; rcases hmz6 _ a with e | a
        · have := hjl _ (Or.inl rfl); omega
        · exact PRg.nOh a
      · exact fun a => PRg.nOl (oz _ a)
      · exact fun a => PRg.nOh (oz _ a)
      · intro z hz
        rcases rfrom_hopB gf rfl hz with rfl | hz
        · exact Or.inl ⟨by omega, hVn _ (by omega), fun bz hbz => by rw [gf] at hbz; cases hbz; rfl⟩
        rcases rfrom_hopB gs6 rfl hz with rfl | hz
        · exact Or.inl ⟨by omega, hVn _ (by omega), fun bz hbz => by rw [gs6] at hbz; cases hbz; rfl⟩
        rcases rfrom_hopB gm6 rfl hz with rfl | hz
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr hz)
    obtain ⟨D6, b6, ag6, hf6, hl6, R6⟩ := PES
    have hpk : s.kin = 0 → s.head ≠ s.plain ∧ s.last ≠ s.plain := fun hk =>
      ⟨(PR (Or.inl hk)).1.hp, (PR (Or.inl hk)).1.lp⟩
    have hhg6 : HoonMap.get g6.blocks s.head = some hed := by
      rw [ag6 _ (hjl _ (Or.inl rfl)) fun hk => (hpk hk).1]; exact hhg
    have hlg6 : HoonMap.get g6.blocks s.last = some x3 := by
      rw [ag6 _ (hjl _ (Or.inr rfl)) fun hk => (hpk hk).2]; exact hlg
    generalize softFreeF (Map := Map) g6.blocks s.last _ (softFuel g6.blocks) [o] [] = sf at k16
    rcases sf with _ | ⟨_ | _⟩
    · simp [crashM] at k16
    · try dsimp only at k16
      obtain ⟨f8, g8, e8, k17⟩ := bind_some k16
      simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at k17
      obtain ⟨-, rfl⟩ := k17
      exact ds_softFlagR D6 e8 (fun z hz => hVn z (Nat.le_trans b6 hz)) hhg6 hhf hlg6 hlf hla hne hl6 htr hjl hf6 R6
    · try dsimp only at k16
      obtain ⟨first, g8, e8, k18⟩ := bind_some k16
      obtain ⟨u9, g9, e9, e10⟩ := bind_some k18
      have hlt6 : lt.there < g6.bo := by omega
      obtain ⟨D8, S8, x8⟩ := ds_tryFold fail _ (fun _ _ _ _ => rfl) _ lt.there D6 e8 hlt6 hf6
      have sb := S8.bo
      have hH := hjl _ (Or.inl rfl)
      have hL := hjl _ (Or.inr rfl)
      have hhg8 : HoonMap.get g8.blocks s.head = some hed := by rw [S8.old _ (by omega)]; exact hhg6
      have hlg8 : HoonMap.get g8.blocks s.last = some x3 := by rw [S8.old _ (by omega)]; exact hlg6
      obtain ⟨b9, r9, d9, gh9, oh9⟩ := emir_facts D8.drop e9
      have D9 := D8.emirKeep hhg8 hjh e9
      have hlg9 : HoonMap.get g9.blocks s.last = some x3 := by rw [oh9 _ (Ne.symm hne)]; exact hlg8
      have hreach : ∀ z, RFrom g9.blocks first z →
          g6.bo ≤ z ∨ RFrom g6.blocks lt.there z ∨ RFrom g6.blocks fail z := by
        intro z hz
        have hz8 := rfrom_sameFin oh9 hhg8 gh9 rfl _ _ hz
        have tr : ∀ t, t < g6.bo → RFrom g8.blocks t z → RFrom g6.blocks t z := fun t ht a =>
          (rfrom_add D6.jl S8.old ht).mp a
        rcases x8 with rfl | ⟨a1, a2⟩
        · exact Or.inr (Or.inl (tr _ hlt6 hz8))
        · rcases rfrom_conf S8.conf hz8 a1 with a | ⟨ex, hx, a⟩
          · exact Or.inl a
          · rcases hx with rfl | rfl
            · exact Or.inr (Or.inl (tr _ hlt6 a))
            · exact Or.inr (Or.inr (tr _ hf6 a))
      have up : ∀ t z, t < g6.bo → RFrom g6.blocks t z → RFrom g9.blocks t z := fun t z ht a =>
        rfrom_sameFin (fun x hx => (oh9 x hx).symm) gh9 hhg8 rfl _ _ ((rfrom_add D6.jl S8.old ht).mpr a)
      have hfst : first < g9.bo := by rcases x8 with rfl | ⟨_, a2⟩ <;> omega
      refine D9.emir (Q := fun _ => False) e10 (by omega) rfl
        (fun J hJ => by simp only [getJmps, List.mem_singleton] at hJ; subst hJ; exact hfst)
        (fun J hJ r hr => by simp only [getJmps, List.mem_singleton] at hJ; subst hJ; simp [jmp0] at hr)
        (fun J hJ hr => by
          simp only [getJmps, List.mem_singleton] at hJ; subst hJ
          rcases hreach _ hr with a | a | a
          · omega
          · exact D6.nc _ _ _ hlg6 (by rw [hlf]; exact List.mem_singleton_self _) a
          · rcases R6 _ a with ⟨a1, -⟩ | ⟨-, a2, -⟩
            · omega
            · exact a2 (RFrom.refl _))
        (fun J hJ r hr => by simp only [getJmps, List.mem_singleton] at hJ; subst hJ; simp [jmp0] at hr)
        (fun J hJ z hz => by
          simp only [getJmps, List.mem_singleton] at hJ; subst hJ
          rcases hreach _ hz with a | a | a
          · refine Or.inr ⟨hVn _ (by omega), fun bz hbz p hp => ?_⟩
            have hzh : z ≠ s.head := fun e => by subst e; omega
            rw [oh9 _ hzh] at hbz
            exact Or.inr ((S8.new z bz a hbz).1 p hp)
          · exact Or.inl (RFrom.step hlg9 (j := lt) (by rw [hlf]; exact List.mem_singleton_self _) (up _ _ hlt6 a))
          · rcases R6 _ a with ⟨a1, a2, a3⟩ | ⟨a1, -, -⟩
            · refine Or.inr ⟨a2, fun bz hbz p hp => ?_⟩
              have hz6 : z < g6.bo := rfrom_lt D6.jl a hf6
              have hzh : z ≠ s.head := fun e => by subst e; omega
              rw [oh9 _ hzh, S8.old _ hz6] at hbz
              rw [a3 _ hbz] at hp; exact absurd hp List.not_mem_nil
            · exact Or.inl (up _ _ (by omega) a1))
        (fun _ _ _ _ _ _ _ _ h => h)

#check @ds_softEmit

#print axioms ds_softEmit

/-! ## `+soft-done` -/

/-- **`+soft-done` over a list keeps `DS`** (with `RG` and each later entry's `SoftEnt`, as
`rg_softDoneL`): at every entry, the premises of `ds_softEmit`; `EmitPre` at the state where the
entry's `+soft-emit` starts. -/
theorem ds_softDoneL {V : Nat → List Nat} {B : Nat} (hVn : ∀ z, B ≤ z → V z = []) :
    ∀ (l : List (Nat × SoftCall)) {g g' : Comp.Gen Map} {u : Unit}, DS V g → RG g → B ≤ g.bo →
    (∀ p ∈ l, SoftEnt g p.2) → l.Pairwise SoftApart →
    (∀ p ∈ l, ∀ q ∈ p.2.req, ∀ y ∈ flattenNeed q.2, y ∈ V p.2.head) →
    (∀ p ∈ l, p.2.kin = 2 → ∀ a body, p.2.aux = some (a, body) → a ≠ p.2.head ∧ a ≠ p.2.last ∧ a ≠ p.2.plain) →
    (∀ pre o s rest g1, l = pre ++ (o, s) :: rest → (softDoneL softEmit pre : CM Map Unit) g = some ((), g1) →
      EmitPre V g1 s) →
    (softDoneL softEmit l : CM Map Unit) g = some (u, g') → DS V g'
  | [], g, g', u, D, R, hB, _, _, _, _, _, e => by
    simp only [softDoneL, pure_apply, Option.some.injEq, Prod.mk.injEq] at e
    obtain ⟨-, rfl⟩ := e; exact D
  | (o, s) :: rest, g, g', u, D, R, hB, hE, hP, hq, hx, hpre, e => by
    simp only [softDoneL] at e
    obtain ⟨u1, g1, e1, e2⟩ := bind_some e
    have P0 := hpre [] o s rest g rfl rfl
    have D1 := ds_softEmit D (hE _ List.mem_cons_self) P0 (fun z hz => hVn z (Nat.le_trans hB hz))
      (hq _ List.mem_cons_self) (hx _ List.mem_cons_self) e1
    obtain ⟨R1, F1, K1⟩ := rg_softEmit R (hE _ List.mem_cons_self) e1
    have hP' := List.pairwise_cons.mp hP
    exact ds_softDoneL hVn rest D1 R1 (Nat.le_trans hB F1.bo)
      (fun p hp => (hE p (List.mem_cons_of_mem _ hp)).keep R
        (fun x hlt hx => K1 x hlt (fun hl => by
          rcases hx with rfl | rfl
          · exact (hP'.1 p hp _ hl).1 rfl
          · exact (hP'.1 p hp _ hl).2 rfl)) F1.bo) hP'.2
      (fun p hp => hq p (List.mem_cons_of_mem _ hp)) (fun p hp => hx p (List.mem_cons_of_mem _ hp))
      (fun pre o' s' rest' g2 hl e' => hpre ((o, s) :: pre) o' s' rest' g2 (by rw [hl]; rfl) (by
        show ((softEmit o s : CM Map Unit) >>= fun _ => softDoneL softEmit pre) g = _
        rw [bind_apply, e1]; exact e'))
      e2

/-- A virtual parameter of the soft map: a register of a req need of an entry whose head is the label. -/
theorem softV_mem {sf : Map SoftCall} {z p : Nat} :
    p ∈ softV sf z ↔ ∃ k c, HoonMap.get sf k = some c ∧ c.head = z ∧ ∃ q ∈ c.req, p ∈ flattenNeed q.2 := by
  unfold softV
  constructor
  · intro h
    obtain ⟨k, -, hk⟩ := List.mem_flatMap.mp h
    split at hk
    · rename_i c hc
      split at hk
      · rename_i hz
        obtain ⟨q, hq, hp⟩ := List.mem_flatMap.mp hk
        exact ⟨k, c, hc, hz, q, hq, hp⟩
      · exact absurd hk List.not_mem_nil
    · exact absurd hk List.not_mem_nil
  · rintro ⟨k, c, hc, hz, q, hq, hp⟩
    refine List.mem_flatMap.mpr ⟨k, (HoonMapKeys.mem_keys sf k).2 (by simp [hc]), ?_⟩
    rw [hc]; simp only [hz, if_true]
    exact List.mem_flatMap.mpr ⟨q, hq, hp⟩

variable {S : Type} [HoonSet S]

/-- **`SoftEntG` at every entry where `+soft-done` starts** (the second clause of `softEnt_fin`, a
theorem under `RunPre`, `SoftCases` and `CovNode`: `softEntEnd_of`). -/
def SoftEntEnd (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (nm : Nomm) (ord : NeedOrd) (less : Cape) : Prop :=
  ∀ nex g1 nedFinal g2 u g3,
    runLCS2 (S := S) (Map := Map) env snd Option.none nm CGoalL.done [] (GenSf.ofGen gen0) = some (nex, g1) →
    (needOrdAllocRegs ord : CM Map Need) g1.g = some (nedFinal, g2) →
    coerceLazyLS nedFinal less nex.th.there nex.laz ⟨g2, g1.soft⟩ = some (u, g3) →
    ∀ k s, HoonMap.get g3.soft k = some s → SoftEntG g3.g k s

theorem softEntEnd_of {env : CallEnv} {snd : Nomm → NeedOrd → Bool} {nm : Nomm} {ord : NeedOrd} {less : Cape}
    (hpre : Comp.RunPre env snd true Option.none nm) (hC : Comp.SoftCases env nm)
    (hcov : ∀ nex g1 nedFinal g2,
      runLCS2 (S := S) (Map := Map) env snd Option.none nm CGoalL.done [] (GenSf.ofGen gen0) = some (nex, g1) →
      (needOrdAllocRegs ord : CM Map Need) g1.g = some (nedFinal, g2) →
      Nodes (fun _ s => CovNode Map nedFinal less s) 0 nex.laz) :
    SoftEntEnd (S := S) (Map := Map) env snd nm ord less := fun nex g1 nedFinal g2 u g3 h1 h2 h3 =>
  (Comp.softEnt_fin hpre hC h1 h2 (hcov nex g1 nedFinal g2 h1 h2) h3).2.1

/-- **What `+soft-done`'s steps ask that is not proved from the run** (named premises, at the state
where `+soft-done` starts): every jump argument below `re` (`ArgLt`, EXECUTED at the first call with a
`req` by `checks/Ska/DownParDistCheck.lean`), and at each entry of `tapS`, at the state its
`+soft-emit` starts, `EmitPre` (`head ≠ last` and `MeanRub` EXECUTED by `DownParDistCheck`, `head`
reaches `last` by `DownParEmitCheck`). -/
def SoftDonePre (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (tapS : Map SoftCall → List (Nat × SoftCall))
    (nm : Nomm) (ord : NeedOrd) (less : Cape) : Prop :=
  ∀ nex g1 nedFinal g2 u g3,
    runLCS2 (S := S) (Map := Map) env snd Option.none nm CGoalL.done [] (GenSf.ofGen gen0) = some (nex, g1) →
    (needOrdAllocRegs ord : CM Map Need) g1.g = some (nedFinal, g2) →
    coerceLazyLS nedFinal less nex.th.there nex.laz ⟨g2, g1.soft⟩ = some (u, g3) →
    ArgLt g3.g.blocks g3.g.re ∧
    ∀ pre o s rest g, tapS g3.soft = pre ++ (o, s) :: rest →
      (softDoneL softEmit pre : CM Map Unit) g3.g = some ((), g) → EmitPre (softV g3.soft) g s

/-- **`SoftDoneDP` from its named premises** (C5 3.3): where `+soft-done` starts, `DS` at the soft
map's virtual parameters (`DPV` given; `NoCyc`, labels, jump targets from `RG`; parameters from `AB`;
the req registers below `re` from `softReqEnd_of` and `CoerceOK.req`; `ArgLt` a premise), each
entry's `SoftEnt` and `SoftApart` (`softList_of_map`), the virtual parameters only at heads below
`bo` (`SoftEntEnd`); then `ds_softDoneL`, and `DPV` gives `DownPar`. -/
theorem softDoneDP_of {env : CallEnv} {snd : Nomm → NeedOrd → Bool} {tapS : Map SoftCall → List (Nat × SoftCall)}
    {nm : Nomm} {ord : NeedOrd} {less : Cape}
    (hT : ∀ m x, x ∈ tapS m → HoonMap.get m x.1 = some x.2) (hN : ∀ m, ((tapS m).map Prod.fst).Nodup)
    (hE : SoftEntEnd (S := S) (Map := Map) env snd nm ord less)
    (hP : SoftDonePre (S := S) (Map := Map) env snd tapS nm ord less) :
    SoftDoneDP (S := S) (Map := Map) env snd tapS nm ord less := by
  intro nex g1 nedFinal g2 u g3 g3' h1 h2 h3 h4 hd
  have Pr := runOK_runLCS2 env snd nm Option.none _ _ _ _ _ h1 rg_gen0
    ⟨trivial, (fun _ _ e => by cases e), (fun x hx => False.elim hx), softI_empty _, fun x hp => absurd hp (pl_empty x)⟩
  obtain ⟨R2, -, -, -⟩ := rg_qm (T := fun _ => True) (kdl_qm_needOrd ord) Pr.rg h2
  obtain ⟨R3, -⟩ := rg_quiet (T := fun _ => True) R2 ((qs_coerceLazyLS nedFinal less _ _).q _ _ _ h3)
  have q2 := (kdl_qm_needOrd ord).q _ _ _ h2
  have H2 : SoftMapOK (⟨g2, g1.soft⟩ : GenSf Map).g (⟨g2, g1.soft⟩ : GenSf Map).soft := Pr.soft.ok.quiet Pr.rg q2
  obtain ⟨hEl, hPl⟩ := softList_of_map hT (hN _) (SoftMapOK.coerce h3 R2 H2)
  -- parameters below `re` (`AB`) and the req registers below `re`, as `ab_finState`
  have hC : CoerceOK S Map := coerceOK_holds
  have hR : SoftReqEnd (S := S) (Map := Map) env snd nm := softReqEnd_of env snd nm
  have A0 : AB (GenSf.ofGen (gen0 : Comp.Gen Map)).g := fun k b hb => by
    simp only [GenSf.ofGen, gen0, HoonMap.get_empty] at hb; cases hb
  have A1 := ab_runLCS2 env snd nm Option.none CGoalL.done [] _ _ nex trivial trivial A0 h1
  have G1 := (gx_runLCS2 env snd nm Option.none CGoalL.done [] _ _ nex trivial trivial h1).1
  have A2 : AB g2 := ((abT_of (P := fun _ => True) (nrk_needOrdAllocRegs ord) fun _ _ _ _ _ => trivial).run
    g1.g _ g2 A1 trivial h2).1
  have r2 := ((nrk_needOrdAllocRegs ord).up.up g1.g _ g2 h2).re
  have A3 : AB g3.g := ab_of_le ((hC.np nedFinal less nex.th.there nex.laz (PBR g2.re) (pbr_nil _)).run
    ⟨g2, g1.soft⟩ _ _ A2 trivial h3).1 (hC.re _ _ _ _ _ _ _ h3)
  have G2 : GXL g2.re nex.laz := ⟨G1.1, fun y hy => Nat.lt_of_lt_of_le (G1.2 y hy) r2⟩
  have R1 : SoftReqLt g2 g1.soft := fun k e he p hp => ndLt_mono (hR nex g1 h1 k e he p hp) r2
  have RQ := hC.req _ _ _ _ _ _ _ h3 G2 R1
  obtain ⟨hA, hEP⟩ := hP nex g1 nedFinal g2 u g3 h1 h2 h3
  have hG := hE nex g1 nedFinal g2 u g3 h1 h2 h3
  obtain ⟨-, ⟨ρ, hρ⟩, hjr⟩ := R3.rk
  have D3 : DS (softV g3.soft) g3.g :=
    ⟨hd, noCyc_of_rank hρ, R3.lab, fun k b j hb hj => hjr k b hb j (by rw [← getJmps_eq]; exact hj),
      (ab_iff.mp A3).2, hA, fun z p hp => by
        obtain ⟨k, c, hc, -, q, hq, hp⟩ := softV_mem.mp hp
        exact (RQ k c hc q hq).2 p hp, R3.drop⟩
  have hVn : ∀ z, g3.g.bo ≤ z → softV g3.soft z = [] := fun z hz => by
    rcases hv : softV g3.soft z with _ | ⟨p, _⟩
    · rfl
    · obtain ⟨k, c, hc, hcz, -⟩ := softV_mem.mp (hv ▸ List.mem_cons_self : p ∈ softV g3.soft z)
      have := (hG k c hc).lt c.head (Or.inl rfl)
      omega
  unfold softDone at h4
  rw [if_neg (by rw [R3.drop]; exact Bool.false_ne_true)] at h4
  obtain ⟨⟨u', g'⟩, e, rfl⟩ := Option.map_eq_some_iff.mp h4
  have D' := ds_softDoneL hVn _ D3 R3 (Nat.le_refl _) hEl hPl
    (fun p hp q hq y hy => softV_mem.mpr ⟨p.1, p.2, hT _ p hp, rfl, q, hq, hy⟩)
    (fun p hp hk a body ha => by
      have G := hG p.1 p.2 (hT _ p hp)
      obtain ⟨a', body', ha', hap, -⟩ := G.epil hk
      rw [ha] at ha'; cases ha'
      exact ⟨(G.aux a body ha).1, (G.aux a body ha).2, hap⟩)
    hEP e
  exact downPar_of_downParV D'.dpv

#check @ds_softDoneL
#check @softV_mem
#check @SoftEntEnd
#check @softEntEnd_of
#check @SoftDonePre
#check @softDoneDP_of
#print axioms softDoneDP_of

/-- **`SoftDoneDP` on treaps** (`+tap:by` as `tapS`): `softDoneDP_of` with its two facts of `tapS`
(`TreapMap.mem_tap`, `tap_keys_nodup`). -/
theorem softDoneDP_treap {env : CallEnv} {snd : Nomm → NeedOrd → Bool} {nm : Nomm} {ord : NeedOrd} {less : Cape}
    (hE : SoftEntEnd (S := S) (Map := Compiler.TreapMap Hoon.mugF) env snd nm ord less)
    (hP : SoftDonePre (S := S) (Map := Compiler.TreapMap Hoon.mugF) env snd Compiler.TreapMap.tap nm ord less) :
    SoftDoneDP (S := S) (Map := Compiler.TreapMap Hoon.mugF) env snd Compiler.TreapMap.tap nm ord less :=
  softDoneDP_of (fun m x hx => (Compiler.TreapMap.mem_tap m x.1 x.2).1 hx) (fun m => tap_keys_nodup m) hE hP

#check @softDoneDP_treap
#print axioms softDoneDP_treap

/-- **`DownPar` of the n-ary soft straight, at both values of `pes`** (track C3; track C7: from the
premises of `softDoneDP_of` and `softDoneSt_of_end` in place of `SoftDoneDP` and `SoftDoneSt`): `DPV`
with the soft map's virtual parameters where `+soft-done` starts (`RunEndDPV`), the two facts of
`tapS` (`+tap:by` on treaps: `TreapMap.mem_tap`, `tap_keys_nodup`), `SoftEntEnd` (`softEntEnd_of`),
`SoftDonePre` (executed), and the renaming facts: O41's `KeyDefFree` (written out) at the state
`+to-straight` is handed (after `+coerce-soft` at a bell), and `ArgNoKey` (executed) at the state handed
to `finPes`. -/
theorem downPar_finishLFCS2 {env : CallEnv} {snd : Nomm → NeedOrd → Bool}
    {tapS : Map SoftCall → List (Nat × SoftCall)} {nm : Nomm} {ord : NeedOrd} {less : Cape}
    {bake : Need → Need × List (Nat × Noun)} {pes : Option (Bell × NeedOrd)} {c : Straight Map}
    (h : finishLFCS2 (S := S) env snd tapS nm ord less bake pes = some c)
    (hT : ∀ m x, x ∈ tapS m → HoonMap.get m x.1 = some x.2) (hN : ∀ m, ((tapS m).map Prod.fst).Nodup)
    (hE : RunEndDPV (S := S) (Map := Map) env snd nm ord less)
    (hG : SoftEntEnd (S := S) (Map := Map) env snd nm ord less)
    (hP : SoftDonePre (S := S) (Map := Map) env snd tapS nm ord less)
    (hK : ∀ nex g1 nedFinal g2 g3 g3' g4, FinStages (S := S) env snd tapS nm ord less bake nex g1 nedFinal g2 g3 g3' g4 →
      PesSt env.ring pes (bake nedFinal).1 nex.th.there g4 fun g' => ∀ y, Defd g'.blocks y → HoonMap.get g'.cond y = Option.none)
    (hA : ∀ g4, FinState (S := S) env snd tapS nm ord less bake g4 → ArgNoKey g4.cond g4.blocks) :
    DownPar c.blocks := by
  have hS := softDoneSt_of_end (S := S) (nm := nm) (ord := ord) (less := less) (env := env) (snd := snd) hT hN
  have hD := softDoneDP_of hT hN hG hP
  unfold finishLFCS2 at h
  obtain ⟨⟨nex, g1⟩, h1, h⟩ := Option.bind_eq_some_iff.mp h
  dsimp only at h
  by_cases ha : nex.th.args ≠ []
  · rw [if_pos ha] at h; cases h
  rw [if_neg ha] at h
  obtain ⟨⟨nedFinal, g2⟩, h2, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨u, g3⟩, h3, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨g3', h4, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨u', g4⟩, h5, h⟩ := Option.bind_eq_some_iff.mp h
  have hF : FinState (S := S) env snd tapS nm ord less bake g4 := ⟨nex, g1, nedFinal, g2, g3, g3', h1, h2, h3, h4, h5⟩
  obtain ⟨dp, R⟩ := downPar_finState hS hE hD hF
  have hR := runLFSt_of_softDone (bake := bake) (pes := pes) hS nex g1 nedFinal g2 u g3 g3' u' g4 h1 h2 h3 h4 h5
  have hj : JmpLt g4 := fun k b j hb hj => R.rk.2.2 k b hb j (by rw [← getJmps_eq]; exact hj)
  refine finPes_downPar h hR dp R.lab hj ?_
  have hK4 := hK nex g1 nedFinal g2 g3 g3' g4 ⟨h1, h2, h3, h4, h5⟩
  rcases pes with _ | ⟨b, np⟩
  · exact unproxyArgPar_of hK4 (hA g4 hF)
  · intro x g' e
    exact unproxyArgPar_of (hK4 x g' e)
      (argNoKey_freshNJ (freshNJ_coerceSoftM _ _ _ _ _) (nrk_coerceSoftM _ _ _ _ _).kc e R.lab (hA g4 hF))

#check @downPar_finishLFCS2
#print axioms downPar_finishLFCS2

end Raw
end SkaModel
end Formalization
