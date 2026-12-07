import lemmas.Ska.DownParVSoft
import lemmas.Ska.RawStSoftEmit
import lemmas.Ska.CoerceOKOf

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

end Raw
end SkaModel
end Formalization
