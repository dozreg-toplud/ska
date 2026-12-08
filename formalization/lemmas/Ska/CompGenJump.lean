import lemmas.Ska.RawStCases
import lemmas.Ska.RunTotalBody
import lemmas.Ska.CompSixNxTag
import lemmas.Ska.CompSixNextCond

/-!
# The jump above the labels: a run invariant beside `RunOKGen` (track B16)

`DirFragLabs` (`Glue/DirFrag.lean`) asks of the run under `%done` from `gen0` that its jump and
its entries' labels be pairwise distinct.  Its jump part is a run clause that no `FrameG` field
gives (`labs`, `hi` bound the labels and the jump by the final `bo` only): **`JumpOver nex`**, every
label of the result's entries lies BELOW its jump (B15 7.2, `JL`; EXECUTED in `BakeDirCheck`,
section `The jump above the labels`).  It is carried here as a triple of its own, beside
`RunOKGen`, over `runLC` WHOLE (every nomm, `%6` and every call included; no class premise):

* `BoT P m Q` (`Raw.Trip` at `bo` growing, no state invariant): from `P`, every run of `m` grows
  `bo` and ends with `Q`; `BoT.ofFB` (a leaf from the body frame `FB` of `RunTotalBody.lean`).
* `LabsLt l b` (the labels of `l`'s entries below `b`), `GoalLabsLt`, `GoalJumpOver`.
* **`RunJO rp`**: from a goal whose labels lie below `bo`, a run ends with its labels below `bo`
  and, when the goal's labels lie below its jump, with the result's below the result's jump.
* The steps: `boT_copyL` (the crux: `+copy` emits its jump at `bo`, above every label it keeps),
  `boT_pastL`, `boT_splitL`, `boT_intoL`, `boT_forkL` (by `forkLoop_fresh`, mutual: every label of
  a forked tree is made by the fork, the two trees apart: `forkL_fresh`), `boT_sect`, `boT_lazyShut`, `boT_copyAll`, `boT_simpleNextL`;
  the composites `boT_bin` (a run, `+past`, a run, `+copy`), `runJO_sixNextForkC`,
  `runJO_sixNextSimpleC`, `runJO_sixNextLC` (by fuel), `runJO_sixOther` (`%6` under `%done` or
  `%pick`), `runJO_callPathL`, `runJO_callL`.
* **`runJO_runLC`**: every run of `runLC env sup nm` meets `RunJO`.
* **`jumpOver_done`**: the run under `%done` ends with its jump above every label (`DirFragLabs`'
  jump part).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization
namespace SkaModel
namespace Comp

open Nock Lazy

variable {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map] [HoonMapKeys Map]

/-! ## The clauses -/

/-- The labels of `l`'s entries lie below `b`. -/
def LabsLt (l : Lazy S) (b : Nat) : Prop := ∀ e ∈ entries l, e.1 < b

/-- **The jump above the labels** (B15 7.2, `JL`): every label of the result's entries lies below
its jump. -/
def JumpOver (nex : NextL S) : Prop := ∀ e ∈ entries nex.laz, e.1 < nex.th.there

/-- A goal's labels below `b` (no label at `%done` and `%pick`). -/
def GoalLabsLt : CGoalL S → Nat → Prop
  | CGoalL.next laz _, b => LabsLt laz b
  | _, _ => True

/-- A goal's labels below its jump. -/
def GoalJumpOver : CGoalL S → Prop
  | CGoalL.next laz th => JumpOver ⟨laz, th⟩
  | _ => True

theorem LabsLt.mono {l : Lazy S} {b b' : Nat} (h : LabsLt l b) (hb : b ≤ b') : LabsLt l b' :=
  fun e he => Nat.lt_of_lt_of_le (h e he) hb

theorem labsLt_ofSure (s : Sure S) (b : Nat) : LabsLt (ofSure s) b := fun e he => by
  rw [entries_ofSure] at he; exact absurd he List.not_mem_nil

theorem jumpOver_ofSure (s : Sure S) (j : Jmp) : JumpOver (⟨ofSure s, j⟩ : NextL S) := fun e he => by
  rw [entries_ofSure] at he; exact absurd he List.not_mem_nil

/-- The tree of a two-sided fork with no bond. -/
theorem labsLt_fork1 {s : Sure S} {a c : Nat} {l0 l1 : Lazy S} {b : Nat} (ha : a < b) (hc : c < b)
    (h0 : LabsLt l0 b) (h1 : LabsLt l1 b) : LabsLt (mk s [((a, l0), (c, l1))] []) b := by
  intro e he
  have he' : e = (a, l0) ∨ e ∈ entries l0 ∨ e = (c, l1) ∨ e ∈ entries l1 := by
    simpa [entries, bondEntries, forkEntries, or_assoc] using he
  rcases he' with h | h | h | h
  · rw [h]; exact ha
  · exact h0 e h
  · rw [h]; exact hc
  · exact h1 e h

/-! ## The triple: `bo` grows -/

/-- `bo` grows. -/
abbrev BoLe (g g' : Gen Map) : Prop := g.bo ≤ g'.bo

/-- **The triple**: from `P`, every run of `m` grows `bo` and ends with `Q` (`Raw.Trip` with no
state invariant). -/
abbrev BoT {α : Type} (P : Gen Map → Prop) (m : CM Map α) (Q : α → Gen Map → Prop) : Prop :=
  Raw.Trip (fun g => g) (fun _ => True) BoLe P m Q

/-- A clause that a growing `bo` keeps. -/
def StabB (P : Gen Map → Prop) : Prop := ∀ g g', g.bo ≤ g'.bo → P g → P g'

theorem stabB_labsLt (l : Lazy S) : StabB (Map := Map) fun g => LabsLt l g.bo :=
  fun _ _ k h => h.mono k

theorem stabB_const (p : Prop) : StabB (Map := Map) fun _ => p := fun _ _ _ h => h

namespace BoT

theorem pure' {α : Type} {P : Gen Map → Prop} {Q : α → Gen Map → Prop} {a : α} (h : ∀ g, P g → Q a g) :
    BoT P (pure a : CM Map α) Q := Raw.Trip.pure' (fun g => Nat.le_refl g.bo) h

theorem bind' {α β : Type} {P : Gen Map → Prop} {R : α → Gen Map → Prop} {Q : β → Gen Map → Prop}
    {m : CM Map α} {f : α → CM Map β} (hm : BoT P m R) (hf : ∀ a, BoT (R a) (f a) Q) : BoT P (m >>= f) Q :=
  Raw.Trip.bind' (fun _ _ _ h1 h2 => Nat.le_trans h1 h2) hm hf

theorem fail {α : Type} {P : Gen Map → Prop} {Q : α → Gen Map → Prop} :
    BoT P (fun _ => Option.none : CM Map α) Q := Raw.Trip.fail

theorem ite' {α : Type} {P : Gen Map → Prop} {Q : α → Gen Map → Prop} (c : Prop) [Decidable c]
    {a b : CM Map α} (ha : BoT P a Q) (hb : BoT P b Q) : BoT P (if c then a else b) Q := Raw.Trip.ite' c ha hb

theorem conseq {α : Type} {P P' : Gen Map → Prop} {Q Q' : α → Gen Map → Prop} {m : CM Map α}
    (h : BoT P m Q) (hp : ∀ g, P' g → P g) (hq : ∀ x g, Q x g → Q' x g) : BoT P' m Q' := Raw.Trip.conseq h hp hq

theorem frame {α : Type} {P F : Gen Map → Prop} {Q : α → Gen Map → Prop} {m : CM Map α}
    (h : BoT P m Q) (hF : StabB F) : BoT (fun g => P g ∧ F g) m (fun x g => Q x g ∧ F g) :=
  Raw.Trip.frame h hF

/-- **A leaf from its body frame** (`FB`, `RunTotalBody.lean`): `bo` grows. -/
theorem ofFB {α : Type} {P : Gen Map → Prop} {Q : α → Gen Map → Prop} {m : CM Map α}
    (h : FB (fun _ => True) m) (hq : ∀ g x g', P g → m g = some (x, g') → g.bo ≤ g'.bo → Q x g') :
    BoT P m Q :=
  ⟨fun g x g' _ p e => ⟨trivial, (h g x g' e).bo, hq g x g' p e (h g x g' e).bo⟩⟩

/-- A leaf that keeps a clause a growing `bo` keeps. -/
theorem step {α : Type} {P : Gen Map → Prop} {m : CM Map α} (h : FB (fun _ => True) m) (hP : StabB P) :
    BoT P m (fun _ => P) :=
  ofFB h fun g _ g' p _ k => hP g g' k p

theorem app {α : Type} {P : Gen Map → Prop} {Q : α → Gen Map → Prop} {m : CM Map α} (h : BoT P m Q)
    {g g' : Gen Map} {x : α} (p : P g) (e : m g = some (x, g')) : g.bo ≤ g'.bo ∧ Q x g' := by
  obtain ⟨-, k, q⟩ := Raw.Trip.run h g x g' trivial p e
  exact ⟨k, q⟩

end BoT

/-- **What a run owes**: from a goal whose labels lie below `bo`, its labels below `bo` and, when
the goal's labels lie below its jump, the result's below the result's jump. -/
def RunJO (rp : CGoalL S → List Nat → CM Map (NextL S)) : Prop :=
  ∀ goal region, BoT (fun g => GoalLabsLt goal g.bo) (rp goal region)
    (fun nex g => LabsLt nex.laz g.bo ∧ (GoalJumpOver goal → JumpOver nex))

/-- A run at a goal with no entry: its labels below `bo` and below its jump. -/
theorem RunJO.sure {rp : CGoalL S → List Nat → CM Map (NextL S)} (h : RunJO rp) (s : Sure S) (th : Jmp)
    (region : List Nat) {P : Gen Map → Prop} :
    BoT P (rp (CGoalL.next (ofSure s) th) region) (fun nex g => LabsLt nex.laz g.bo ∧ JumpOver nex) :=
  BoT.conseq (h _ region) (fun g _ => labsLt_ofSure s g.bo) fun _ _ q => ⟨q.1, q.2 (jumpOver_ofSure s th)⟩

/-! ## The steps -/

theorem fbT_emit (b : Blob) : FB (Map := Map) (fun _ => True) (emit b : CM Map Nat) := FB.emit' b

/-- `+emit`: the new label is the old `bo`. -/
theorem boT_emit {P : Gen Map → Prop} (b : Blob) (hP : StabB P) :
    BoT P (emit b : CM Map Nat) (fun o g => P g ∧ o < g.bo) :=
  BoT.ofFB (fbT_emit b) fun g o g' p e k => by
    obtain ⟨rfl, rfl⟩ := Raw.emit_lab e
    exact ⟨hP _ _ k p, by simp only [emitted_bo]; omega⟩

/-- **`+copy` puts its jump above every label**: it emits the jump at `bo` and keeps the labels of
both trees (`copyLazyL_lab`). -/
theorem boT_copyL (first : NextL S) (second : Lazy S) :
    BoT (fun g => LabsLt first.laz g.bo ∧ LabsLt second g.bo) (copyL first second : CM Map (NextL S))
      (fun nex g => LabsLt nex.laz g.bo ∧ JumpOver nex) := by
  constructor
  intro g x g' _ p e
  unfold copyL at e
  obtain ⟨o, g1, e1, e⟩ := bind_some e
  obtain ⟨rfl, rfl⟩ := Raw.emit_lab e1
  obtain ⟨laz, g2, e2, e⟩ := bind_some e
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj e)
  have k := (fb_copyLazyL (E := fun _ => True) g.bo first.laz second trivial (fun _ _ => trivial) _ laz _ e2).bo
  have hl := copyLazyL_lab (Q := fun n => n < g.bo) g.bo first.laz second _ _ laz e2 p.1 p.2
  simp only [emitted_bo] at k
  exact ⟨trivial, by simp only [BoLe]; omega, fun e he => by have := hl e he; omega, fun e he => hl e he⟩

theorem boT_pastL (cod : Bell → Option Bool) (nex : NextL S) (nom : Nomm) (region : List Nat) :
    BoT (fun g => LabsLt nex.laz g.bo) (pastL cod nex nom region : CM Map (NextL S))
      (fun nex' g => LabsLt nex'.laz g.bo) :=
  BoT.ofFB (fb_pastL cod nex nom region) fun g x g' p e k =>
    Raw.pastL_lab (Q := fun n => n < g'.bo) e (fun e he => Nat.lt_of_lt_of_le (p e he) k) id

theorem boT_splitL (nex : NextL S) :
    BoT (fun g => LabsLt nex.laz g.bo) (splitL nex : CM Map (Lazy S × Lazy S × Nat))
      (fun x g => LabsLt x.1 g.bo ∧ LabsLt x.2.1 g.bo) :=
  BoT.ofFB (fb_splitL fun _ _ => trivial) fun g x g' p e k => by
    obtain ⟨a, b⟩ := Raw.splitL_lab (Q := fun n => n < g.bo) e p
    exact ⟨LabsLt.mono a k, LabsLt.mono b k⟩

theorem boT_intoL (nex : NextL S) (axe : Nat) :
    BoT (fun g => LabsLt nex.laz g.bo) (intoL nex axe : CM Map (Lazy S × Lazy S × Nat))
      (fun x g => LabsLt x.1 g.bo ∧ LabsLt x.2.1 g.bo) :=
  BoT.ofFB (fb_intoL fun _ _ => trivial) fun g x g' p e k => by
    obtain ⟨a, b⟩ := Raw.intoL_lab (Q := fun n => n < g.bo) e p
    exact ⟨LabsLt.mono a k, LabsLt.mono b k⟩

theorem boT_lazyShut (o : Nat) (laz : Lazy S) :
    BoT (fun g => LabsLt laz g.bo) (lazyShut o laz : CM Map (Lazy S)) (fun l g => LabsLt l g.bo) :=
  BoT.ofFB (fb_lazyShut trivial fun _ _ => trivial) fun g l g' p e k => by
    rcases Raw.lazyShut_lab e with rfl | h
    · exact p.mono k
    · intro e he; rw [h] at he; exact absurd he List.not_mem_nil

theorem boT_liftPastFork (cod : Bell → Option Bool) (laz : Lazy S) (nom : Nomm) :
    BoT (fun g => LabsLt laz g.bo) (liftO (pastFork cod laz nom) : CM Map (Lazy S)) (fun l g => LabsLt l g.bo) :=
  BoT.ofFB (FB.liftO' _) fun g l g' p e k => by
    unfold liftO at e
    obtain ⟨l', h1, h2⟩ := Option.map_eq_some_iff.mp e
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h2
    exact LabsLt.mono (Raw.pastFork_lab (Q := fun n => n < g.bo) h1 p) k

theorem boT_simpleNextL (goal : CGoalL S) :
    BoT (fun g => GoalLabsLt goal g.bo) (simpleNextL goal : CM Map (NextL S))
      (fun nex g => LabsLt nex.laz g.bo ∧ (GoalJumpOver goal → JumpOver nex)) := by
  unfold simpleNextL
  cases goal with
  | next laz th => exact BoT.pure' fun g h => ⟨h, id⟩
  | done =>
    exact BoT.bind' (BoT.step FB.re' (stabB_const True)) fun r => BoT.bind' (BoT.step (fbT_emit _)
      (stabB_const True)) fun o => BoT.pure' fun g _ => ⟨labsLt_ofSure _ _, fun _ => jumpOver_ofSure _ _⟩
  | pick z o =>
    exact BoT.bind' (BoT.step FB.re' (stabB_const True)) fun r => BoT.bind' (BoT.step (fbT_emit _)
      (stabB_const True)) fun o => BoT.pure' fun g _ => ⟨labsLt_ofSure _ _, fun _ => jumpOver_ofSure _ _⟩

/-! ## `+fork` makes every label of the forked trees, apart -/

/-- Two lists of labels together apart, each label meeting `R` (the two trees `+fork` makes). -/
def Fresh2 (l1 l2 : List Nat) (R : Nat → Prop) : Prop := (l1 ++ l2).Nodup ∧ ∀ x ∈ l1 ++ l2, R x

theorem fresh2_nil (R : Nat → Prop) : Fresh2 [] [] R := ⟨List.nodup_nil, fun _ h => absurd h List.not_mem_nil⟩

theorem Fresh2.mono {l1 l2 : List Nat} {R R' : Nat → Prop} (h : Fresh2 l1 l2 R) (hR : ∀ x, R x → R' x) :
    Fresh2 l1 l2 R' := ⟨h.1, fun x hx => hR x (h.2 x hx)⟩

/-- Two pairs apart, side by side. -/
theorem Fresh2.app {A0 A1 B0 B1 : List Nat} {R1 R2 : Nat → Prop} (hA : Fresh2 A0 A1 R1) (hB : Fresh2 B0 B1 R2)
    (hd : ∀ x, R1 x → R2 x → False) : Fresh2 (A0 ++ B0) (A1 ++ B1) fun x => R1 x ∨ R2 x := by
  have p : List.Perm ((A0 ++ B0) ++ (A1 ++ B1)) ((A0 ++ A1) ++ (B0 ++ B1)) := by
    have := ((@List.perm_append_comm _ B0 A1).append_right B1).append_left A0
    simpa only [List.append_assoc] using this
  refine ⟨p.nodup_iff.mpr (List.nodup_append.mpr ⟨hA.1, hB.1, fun x hx y hy hxy => ?_⟩), fun x hx => ?_⟩
  · subst hxy; exact hd x (hA.2 x hx) (hB.2 x hy)
  · rcases List.mem_append.mp (p.subset hx) with h | h
    · exact Or.inl (hA.2 x h)
    · exact Or.inr (hB.2 x h)

/-- Two new labels in front. -/
theorem Fresh2.cons {l0 l1 : List Nat} {R : Nat → Prop} {u v : Nat} (h : Fresh2 l0 l1 R) (hu : ¬ R u)
    (hv : ¬ R v) (huv : u ≠ v) : Fresh2 (u :: l0) (v :: l1) fun x => x = u ∨ x = v ∨ R x := by
  have p : List.Perm ((u :: l0) ++ (v :: l1)) (u :: v :: (l0 ++ l1)) := (List.perm_middle).cons u
  refine ⟨p.nodup_iff.mpr ?_, fun x hx => ?_⟩
  · refine List.nodup_cons.mpr ⟨fun hm => ?_, List.nodup_cons.mpr ⟨fun hm => hv (h.2 _ hm), h.1⟩⟩
    rcases List.mem_cons.mp hm with hm | hm
    · exact huv hm
    · exact hu (h.2 _ hm)
  · rcases List.mem_cons.mp (p.subset hx) with rfl | hx
    · exact Or.inl rfl
    · rcases List.mem_cons.mp hx with rfl | hx
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (h.2 x hx))

mutual
/-- **`+fork` makes every label of the forked trees**, apart (the two trees together) and in `[g.bo, g'.bo)`. -/
theorem forkLoop_fresh (rc : Nat) : ∀ (l : Lazy S) (o o0 o1 : Nat) (g g' : Gen Map) (x : Lazy S × Lazy S),
    (forkLoop rc l o o0 o1 : CM Map (Lazy S × Lazy S)) g = some (x, g') →
    Fresh2 ((entries x.1).map Prod.fst) ((entries x.2).map Prod.fst) fun y => g.bo ≤ y ∧ y < g'.bo
  | mk sur fk bd, o, o0, o1, g, g', x, e => by
    rw [forkLoop] at e
    obtain ⟨⟨s0, s1⟩, g1, e1, e⟩ := bind_some e
    obtain ⟨⟨f0, f1⟩, g2, e2, e⟩ := bind_some e
    obtain ⟨⟨b0, b1⟩, g3, e3, e⟩ := bind_some e
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj e)
    have F := forkForks_fresh rc fk g1 g2 _ e2
    have B := forkBonds_fresh rc bd g2 g3 _ e3
    have k1 := (fb_forkSure (Map := Map) (E := fun _ => True) sur trivial trivial _ _ _ e1).bo
    have k2 := (fb_forkForks (S := S) (Map := Map) rc fk (fun _ => True) (fun _ _ => trivial) _ _ _ e2).bo
    have k3 := (fb_forkBonds (S := S) (Map := Map) rc bd (fun _ => True) (fun _ _ => trivial) _ _ _ e3).bo
    simp only [entries, List.map_append]
    refine (Fresh2.app B F fun y h1 h2 => by (try simp only at h1 h2); omega).mono fun y h => by (try simp only at h ⊢); omega

theorem forkForks_fresh (rc : Nat) : ∀ (l : List (ForkE S)) (g g' : Gen Map) (x : List (ForkE S) × List (ForkE S)),
    (forkForks rc l : CM Map (List (ForkE S) × List (ForkE S))) g = some (x, g') →
    Fresh2 ((forkEntries x.1).map Prod.fst) ((forkEntries x.2).map Prod.fst) fun y => g.bo ≤ y ∧ y < g'.bo
  | [], g, g', x, e => by
    rw [forkForks] at e
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj e)
    exact fresh2_nil _
  | ((oy, y), (on, n)) :: rest, g, g', x, e => by
    rw [forkForks] at e
    have fbT : ∀ {α : Type} {m : CM Map α} {a : α} {ga gb : Gen Map}, FB (fun _ => True) m →
        m ga = some (a, gb) → ga.bo ≤ gb.bo := fun h e => (h _ _ _ e).bo
    obtain ⟨o0ky, h1, e1, e⟩ := bind_some e
    obtain ⟨o1ky, h2, e2, e⟩ := bind_some e
    obtain ⟨o0kn, h3, e3, e⟩ := bind_some e
    obtain ⟨o1kn, h4, e4, e⟩ := bind_some e
    obtain ⟨oi2y, h5, e5, e⟩ := bind_some e
    obtain ⟨oi2n, h6, e6, e⟩ := bind_some e
    simp only [oo] at e1 e2 e3 e4 e5 e6
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj e1)
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj e2)
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj e3)
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj e4)
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj e5)
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj e6)
    obtain ⟨_, h7, e7, e⟩ := bind_some e
    obtain ⟨_, h8, e8, e⟩ := bind_some e
    obtain ⟨⟨ly0, ly1⟩, h9, e9, e⟩ := bind_some e
    obtain ⟨⟨ln0, ln1⟩, h10, e10, e⟩ := bind_some e
    obtain ⟨py, h11, e11, e⟩ := bind_some e
    obtain ⟨pn, h12, e12, e⟩ := bind_some e
    obtain ⟨oi1y, h13, e13, e⟩ := bind_some e
    obtain ⟨oi1n, h14, e14, e⟩ := bind_some e
    obtain ⟨_, h15, e15, e⟩ := bind_some e
    obtain ⟨_, h16, e16, e⟩ := bind_some e
    obtain ⟨⟨r0, r1⟩, h17, e17, e⟩ := bind_some e
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj e)
    have k7 := fbT (FB.copyTag' (E := fun _ => True) fun _ _ => trivial) e7
    have k8 := fbT (FB.copyTag' (E := fun _ => True) fun _ _ => trivial) e8
    have k9 := fbT (fb_forkLoop rc y (fun _ => True) _ _ _ trivial trivial fun _ _ => trivial) e9
    have k10 := fbT (fb_forkLoop rc n (fun _ => True) _ _ _ trivial trivial fun _ _ => trivial) e10
    have k11 := fbT (FB.proxy' (E := fun _ => True) _ _) e11
    have k12 := fbT (FB.proxy' (E := fun _ => True) _ _) e12
    have k13 := fbT (fbT_emit _) e13
    have k14 := fbT (fbT_emit _) e14
    have k15 := fbT (FB.insertHop' (E := fun _ => True) trivial trivial) e15
    have k16 := fbT (FB.insertHop' (E := fun _ => True) trivial trivial) e16
    have k17 := fbT (fb_forkForks rc rest (fun _ => True) fun _ _ => trivial) e17
    have Y := forkLoop_fresh rc y _ _ _ _ _ _ e9
    have N := forkLoop_fresh rc n _ _ _ _ _ _ e10
    have R := forkForks_fresh rc rest _ _ _ e17
    simp only at k7 k8 k9 k10 k11 k12 k13 k14 k15 k16 k17 Y N R ⊢
    simp only [forkEntries, List.map_append, List.map_cons]
    have Y' := Y.cons (u := g.bo) (v := g.bo + 1) (by omega) (by omega) (by omega)
    have N' := N.cons (u := g.bo + 1 + 1) (v := g.bo + 1 + 1 + 1) (by omega) (by omega) (by omega)
    exact ((Y'.app N' fun z h1 h2 => by (try simp only at h1 h2); omega).app R fun z h1 h2 => by (try simp only at h1 h2); omega).mono fun z h => by (try simp only at h ⊢); omega

theorem forkBonds_fresh (rc : Nat) : ∀ (l : List (Nat × Lazy S)) (g g' : Gen Map)
    (x : List (Nat × Lazy S) × List (Nat × Lazy S)),
    (forkBonds rc l : CM Map (List (Nat × Lazy S) × List (Nat × Lazy S))) g = some (x, g') →
    Fresh2 ((bondEntries x.1).map Prod.fst) ((bondEntries x.2).map Prod.fst) fun y => g.bo ≤ y ∧ y < g'.bo
  | [], g, g', x, e => by
    rw [forkBonds] at e
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj e)
    exact fresh2_nil _
  | (ob, lb) :: rest, g, g', x, e => by
    rw [forkBonds] at e
    have fbT : ∀ {α : Type} {m : CM Map α} {a : α} {ga gb : Gen Map}, FB (fun _ => True) m →
        m ga = some (a, gb) → ga.bo ≤ gb.bo := fun h e => (h _ _ _ e).bo
    obtain ⟨o0k, h1, e1, e⟩ := bind_some e
    obtain ⟨o1k, h2, e2, e⟩ := bind_some e
    obtain ⟨oi2, h3, e3, e⟩ := bind_some e
    simp only [oo] at e1 e2 e3
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj e1)
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj e2)
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj e3)
    obtain ⟨_, h4, e4, e⟩ := bind_some e
    obtain ⟨⟨l0, l1⟩, h5, e5, e⟩ := bind_some e
    obtain ⟨p, h6, e6, e⟩ := bind_some e
    obtain ⟨oi1, h7, e7, e⟩ := bind_some e
    obtain ⟨_, h8, e8, e⟩ := bind_some e
    obtain ⟨⟨r0, r1⟩, h9, e9, e⟩ := bind_some e
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj e)
    have k4 := fbT (FB.copyTag' (E := fun _ => True) fun _ _ => trivial) e4
    have k5 := fbT (fb_forkLoop rc lb (fun _ => True) _ _ _ trivial trivial fun _ _ => trivial) e5
    have k6 := fbT (FB.proxy' (E := fun _ => True) _ _) e6
    have k7 := fbT (fbT_emit _) e7
    have k8 := fbT (FB.insertHop' (E := fun _ => True) trivial trivial) e8
    have k9 := fbT (fb_forkBonds rc rest (fun _ => True) fun _ _ => trivial) e9
    have L := forkLoop_fresh rc lb _ _ _ _ _ _ e5
    have R := forkBonds_fresh rc rest _ _ _ e9
    simp only at k4 k5 k6 k7 k8 k9 L R ⊢
    simp only [bondEntries, List.map_append, List.map_cons]
    have L' := L.cons (u := g.bo) (v := g.bo + 1) (by omega) (by omega) (by omega)
    exact (L'.app R fun z h1 h2 => by (try simp only at h1 h2); omega).mono fun z h => by (try simp only at h ⊢); omega
end

/-- **`+fork`'s trees**: labels apart (both together), at or above the start; a goal without a root fork
gives trees without one. -/
theorem forkL_fresh {nex : NextL S} {rc : Nat} {g g' : Gen Map} {x : NextL S × NextL S}
    (e : (forkL nex rc : CM Map (NextL S × NextL S)) g = some (x, g')) :
    ((entries x.1.laz).map Prod.fst ++ (entries x.2.laz).map Prod.fst).Nodup ∧
      (∀ y ∈ (entries x.1.laz).map Prod.fst ++ (entries x.2.laz).map Prod.fst, g.bo ≤ y) ∧
      (nex.laz.fork = [] → x.1.laz.fork = [] ∧ x.2.laz.fork = []) := by
  unfold forkL at e
  obtain ⟨o0, g1, e1, e⟩ := bind_some e
  obtain ⟨o1, g2, e2, e⟩ := bind_some e
  simp only [oo] at e1 e2
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj e1)
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj e2)
  split at e
  · cases e
  · obtain ⟨⟨l0, l1⟩, g3, e3, e⟩ := bind_some e
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj e)
    have F := forkLoop_fresh rc nex.laz _ _ _ _ _ _ e3
    refine ⟨F.1, fun y hy => ?_, fun hf => ?_⟩
    · have := (F.2 y hy).1; simp only at this; omega
    · rcases hl : nex.laz with ⟨s, fk, bd⟩
      rw [hl] at e3 hf
      simp only [Lazy.fork] at hf
      subst hf
      rw [forkLoop] at e3
      obtain ⟨⟨s0, s1⟩, ga, ea, e3⟩ := bind_some e3
      obtain ⟨⟨f0, f1⟩, gb, eb, e3⟩ := bind_some e3
      obtain ⟨⟨b0, b1⟩, gc, ec, e3⟩ := bind_some e3
      simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at e3
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := e3
      rw [forkForks] at eb
      simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at eb
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := eb
      exact ⟨rfl, rfl⟩

theorem boT_forkL {P : Gen Map → Prop} (nex : NextL S) (rc : Nat) :
    BoT P (forkL nex rc : CM Map (NextL S × NextL S)) (fun x g => LabsLt x.1.laz g.bo ∧ LabsLt x.2.laz g.bo) :=
  BoT.ofFB (fb_forkL fun _ _ => trivial) fun g x g' p e k => by
    unfold forkL at e
    obtain ⟨o0, g1, e1, e⟩ := bind_some e
    obtain ⟨o1, g2, e2, e⟩ := bind_some e
    split at e
    · cases e
    · obtain ⟨⟨l0, l1⟩, g3, e3, e⟩ := bind_some e
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj e)
      have F := forkLoop_fresh rc nex.laz _ _ _ _ _ _ e3
      exact ⟨fun e he => (F.2 e.1 (List.mem_append_left _ (List.mem_map_of_mem he))).2,
        fun e he => (F.2 e.1 (List.mem_append_right _ (List.mem_map_of_mem he))).2⟩

/-- `+sect`: the two new labels and the branches' trees. -/
theorem boT_sect (nex0 nex1 : NextL S) (o0 o1 : Nat) (rb : List Nat) (cb cw : Map (Nat × List Nat)) :
    BoT (fun g => LabsLt nex0.laz g.bo ∧ LabsLt nex1.laz g.bo) (sect nex0 nex1 o0 o1 rb cb cw : CM Map (Lazy S × Nat × Nat))
      (fun x g => LabsLt x.1 g.bo) := by
  constructor
  intro g x g' _ p e
  have k := (fb_sect (E := fun _ => True) g x g' e).bo
  refine ⟨trivial, k, ?_⟩
  unfold sect at e
  split at e
  · cases e
  · obtain ⟨o0b, g1, e1, e⟩ := bind_some e
    obtain ⟨rfl, rfl⟩ := Raw.emit_lab e1
    obtain ⟨o1b, g2, e2, e⟩ := bind_some e
    obtain ⟨rfl, rfl⟩ := Raw.emit_lab e2
    obtain ⟨_, g3, e3, e⟩ := bind_some e
    obtain ⟨_, g4, e4, e⟩ := bind_some e
    obtain ⟨g5, g5', e5, e⟩ := bind_some e
    simp only [get] at e5
    obtain ⟨rfl, rfl⟩ := e5
    have k3 := ((FB.setTag' (E := fun _ => True) _ trivial) _ _ _ e3).bo
    have k4 := ((FB.setTag' (E := fun _ => True) _ trivial) _ _ _ e4).bo
    simp only [emitted_bo] at k3
    dsimp only at e
    have fin : ∀ {g6 : Gen Map}, g4.bo ≤ g6.bo →
        LabsLt (mk Sure.bunt [((g.bo, nex0.laz), ((g.emitted ⟨[], [], Termin.hop nex0.th⟩).bo, nex1.laz))] []) g6.bo :=
      fun k6 => labsLt_fork1 (by omega) (by simp only [emitted_bo]; omega)
        (p.1.mono (by omega)) (p.2.mono (by omega))
    by_cases hd : g4.drop = true
    · rw [if_pos hd] at e
      obtain ⟨ex, rfl⟩ := sect_tail e
      rw [ex]; exact fin (Nat.le_refl _)
    · rw [if_neg hd] at e
      obtain ⟨u, g6, e6, e⟩ := bind_some e
      obtain ⟨ex, rfl⟩ := sect_tail e
      rw [ex]; exact fin ((fb_sectThread (E := fun _ => True)) _ _ _ e6).bo

/-- `+copy` of each `by` in turn: the labels kept, the jump above them once one is copied. -/
theorem boT_copyAll : ∀ (nex : NextL S) (bys : List (Lazy S)),
    BoT (fun g => LabsLt nex.laz g.bo ∧ ∀ b ∈ bys, LabsLt b g.bo) (copyAll nex bys : CM Map (NextL S))
      (fun r g => LabsLt r.laz g.bo ∧ (JumpOver nex → JumpOver r))
  | nex, [] => by
    unfold copyAll
    exact BoT.pure' fun g h => ⟨h.1, id⟩
  | nex, b :: rest => by
    unfold copyAll
    refine BoT.bind' (BoT.conseq (BoT.frame (boT_copyL nex b) (F := fun g => ∀ c ∈ rest, LabsLt c g.bo)
      (fun g g' k h c hc => (h c hc).mono k))
      (fun g h => ⟨⟨h.1, h.2 b List.mem_cons_self⟩, fun c hc => h.2 c (List.mem_cons_of_mem _ hc)⟩)
      (fun x g h => h)) fun nex' => ?_
    exact BoT.conseq (BoT.frame (boT_copyAll nex' rest) (stabB_const (JumpOver nex')))
      (fun g h => ⟨⟨h.1.1, h.2⟩, h.1.2⟩) fun r g h => ⟨h.1.1, fun _ => h.1.2 h.2⟩

/-! ## The composites -/

theorem StabB.and {P Q : Gen Map → Prop} (h1 : StabB P) (h2 : StabB Q) : StabB fun g => P g ∧ Q g :=
  fun g g' k h => ⟨h1 g g' k h.1, h2 g g' k h.2⟩

theorem stabB_lt (o : Nat) : StabB (Map := Map) fun g => o < g.bo := fun _ _ k h => Nat.lt_of_lt_of_le h k

theorem stabB_goalLabsLt (goal : CGoalL S) : StabB (Map := Map) fun g => GoalLabsLt goal g.bo := by
  intro g g' k h
  cases goal with
  | next laz th => exact LabsLt.mono h k
  | done => trivial
  | pick _ _ => trivial

/-- A leaf whose result carries nothing. -/
theorem BoT.any {α : Type} {P : Gen Map → Prop} {m : CM Map α} (h : FB (fun _ => True) m) :
    BoT P m (fun _ _ => True) :=
  BoT.ofFB h fun _ _ _ _ _ _ => trivial

/-- A run's labels below `bo`. -/
theorem RunJO.labs {rp : CGoalL S → List Nat → CM Map (NextL S)} (h : RunJO rp) (goal : CGoalL S)
    (region : List Nat) :
    BoT (fun g => GoalLabsLt goal g.bo) (rp goal region) (fun nex g => LabsLt nex.laz g.bo) :=
  BoT.conseq (h goal region) (fun _ h => h) fun _ _ q => q.1

theorem RunJO.sureL {rp : CGoalL S → List Nat → CM Map (NextL S)} (h : RunJO rp) (s : Sure S) (th : Jmp)
    (region : List Nat) {P : Gen Map → Prop} :
    BoT P (rp (CGoalL.next (ofSure s) th) region) (fun nex g => LabsLt nex.laz g.bo) :=
  BoT.conseq (h.sure s th region) (fun _ h => h) fun _ _ q => q.1

theorem fbT_collapseLazyAtomL (nex : NextL S) :
    FB (Map := Map) (fun _ => True) (collapseLazyAtomL nex : CM Map (Option (Nat × Nat))) := by
  unfold collapseLazyAtomL
  refine FB.ite' _ FB.fail (FB.ite' _ (FB.pure' _) ?_)
  refine FB.bind' (FB.sureRequireLook' _) fun ned => FB.bind' ?_ fun x => ?_
  · split
    · exact FB.pure' _
    · exact FB.bind' FB.re' fun _ => FB.pure' _
    · exact FB.bind' FB.re' fun _ => FB.bind' (FB.emit' _) fun _ => FB.pure' _
    · exact FB.bind' (FB.emit' _) fun _ => FB.pure' _
  · rcases x with ⟨r, there⟩
    exact FB.bind' FB.get' fun g => FB.ite' _ (FB.pure' _)
      (FB.bind' (fb_walkLazy fun e _ => fb_collapseGate trivial) fun _ => FB.pure' _)

theorem fbT_callBlockL (b : Bell) (key : Option Noun) (subV : List Nat) (goal : CGoalL S) :
    FB (Map := Map) (fun _ => True) (callBlockL b key subV goal : CM Map Nat) := by
  unfold callBlockL
  split
  · exact FB.emit' _
  · refine FB.bind' (fb_simpleNextL _) fun nex => FB.bind' (fb_kerf fun _ _ => trivial) fun a => ?_
    rcases a with ⟨out, pro⟩
    exact FB.emit' _

theorem boT_bombL {P : Gen Map → Prop} (miss : Option Nat) :
    BoT P (bombL miss : CM Map (NextL S)) (fun nex g => LabsLt nex.laz g.bo ∧ JumpOver nex) := by
  unfold bombL
  exact BoT.bind' (BoT.any (fbT_emit _)) fun o => BoT.pure' fun g _ => ⟨labsLt_ofSure _ _, jumpOver_ofSure _ _⟩

/-- **A run, `+past`, a run at the tree `lp`, `+copy`** (`%cons`, `%5`, `%10`, the calls): the
result's jump is `+copy`'s, above every label. -/
theorem boT_bin (cod : Bell → Option Bool) {P : Gen Map → Prop} {m : CM Map (NextL S)}
    {rp : CGoalL S → List Nat → CM Map (NextL S)} (hm : BoT P m (fun nex g => LabsLt nex.laz g.bo))
    (hp : RunJO rp) (p : Nomm) (lp : Lazy S) (region : List Nat) :
    BoT (fun g => P g ∧ LabsLt lp g.bo) (do
      let nex2 ← m
      let nex2 ← pastL cod nex2 p region
      let nex1 ← rp (CGoalL.next lp nex2.th) region
      copyL nex1 nex2.laz : CM Map (NextL S)) (fun nex g => LabsLt nex.laz g.bo ∧ JumpOver nex) := by
  refine BoT.bind' (BoT.frame hm (stabB_labsLt lp)) fun nex2 => ?_
  refine BoT.bind' (BoT.frame (boT_pastL cod nex2 p region) (stabB_labsLt lp)) fun nex2' => ?_
  refine BoT.bind' (BoT.conseq (BoT.frame (hp (CGoalL.next lp nex2'.th) region) (stabB_labsLt nex2'.laz))
    (fun g h => ⟨h.2, h.1⟩) (fun x g h => h)) fun nex1 => ?_
  exact BoT.conseq (boT_copyL nex1 nex2'.laz) (fun g h => ⟨h.1.1, h.2⟩) (fun _ _ h => h)

/-- The end of `%6` at a `%pick` test: `+copy`, or a hop, `+lazy-shut` and `+copy`. -/
theorem boT_shutCopy (nexC : NextL S) (lazy : Lazy S) :
    BoT (fun g => LabsLt nexC.laz g.bo ∧ LabsLt lazy g.bo)
      (if !(lazyBig (softLess noSoft lazy)) then copyL nexC lazy else do
        let o ← emit ⟨[], [], Termin.hop nexC.th⟩
        let lazy ← lazyShut o lazy
        copyL ⟨nexC.laz, jmp0 o⟩ lazy : CM Map (NextL S))
      (fun nex g => LabsLt nex.laz g.bo ∧ JumpOver nex) := by
  refine BoT.ite' _ (boT_copyL nexC lazy) ?_
  refine BoT.bind' (BoT.step (fbT_emit _) ((stabB_labsLt _).and (stabB_labsLt _))) fun o => ?_
  refine BoT.bind' (BoT.conseq (BoT.frame (boT_lazyShut o lazy) (stabB_labsLt nexC.laz)) (fun g h => ⟨h.2, h.1⟩)
    (fun x g h => h)) fun lazy' => ?_
  exact BoT.conseq (boT_copyL ⟨nexC.laz, jmp0 o⟩ lazy') (fun g h => ⟨h.2, h.1⟩) (fun _ _ h => h)

/-- **`%6` under `%done` or `%pick`** (the text of `runLC`'s case for a goal that is not `%next`). -/
theorem runJO_sixOther (cod : Bell → Option Bool) {rp rq rr : CGoalL S → List Nat → CM Map (NextL S)}
    (p : Nomm) (hp : RunJO rp) (hq : RunJO rq) (hr : RunJO rr) (goal : CGoalL S) (region : List Nat) :
    BoT (fun g => GoalLabsLt goal g.bo) (do
      let nex1 ← rr goal region
      let nex0 ← rq goal region
      let yes ← emit ⟨[], [], Termin.hop nex0.th⟩
      let nuh ← emit ⟨[], [], Termin.hop nex1.th⟩
      setTag yes region
      setTag nuh region
      if nex0.th.args ≠ [] then fun _ => Option.none else
      if nex1.th.args ≠ [] then fun _ => Option.none else
      let lazy ← liftO (pastFork cod (mk Sure.bunt [((yes, nex0.laz), (nuh, nex1.laz))] []) p)
      let nexCond ← rp (CGoalL.pick (jmp0 yes) (jmp0 nuh)) region
      if !(lazyBig (softLess noSoft lazy)) then copyL nexCond lazy else do
        let o ← emit ⟨[], [], Termin.hop nexCond.th⟩
        let lazy ← lazyShut o lazy
        copyL ⟨nexCond.laz, jmp0 o⟩ lazy : CM Map (NextL S))
      (fun nex g => LabsLt nex.laz g.bo ∧ JumpOver nex) := by
  refine BoT.bind' (BoT.conseq (BoT.frame (hr.labs goal region) (stabB_goalLabsLt goal)) (fun g h => ⟨h, h⟩)
    (fun x g h => h)) fun nex1 => ?_
  refine BoT.bind' (BoT.conseq (BoT.frame (hq.labs goal region) (stabB_labsLt nex1.laz)) (fun g h => ⟨h.2, h.1⟩)
    (fun x g h => h)) fun nex0 => ?_
  have s01 := (stabB_labsLt (Map := Map) nex0.laz).and (stabB_labsLt nex1.laz)
  refine BoT.bind' (boT_emit _ s01) fun yes => ?_
  refine BoT.bind' (boT_emit _ (s01.and (stabB_lt yes))) fun nuh => ?_
  have s2 := (s01.and (stabB_lt yes)).and (stabB_lt (Map := Map) nuh)
  refine BoT.bind' (BoT.step (FB.setTag' _ trivial) s2) fun _ => BoT.bind' (BoT.step (FB.setTag' _ trivial) s2)
    fun _ => BoT.ite' _ BoT.fail (BoT.ite' _ BoT.fail ?_)
  refine BoT.bind' (BoT.conseq (boT_liftPastFork cod _ p)
    (fun g h => labsLt_fork1 h.1.2 h.2 h.1.1.1 h.1.1.2) (fun x g h => h)) fun lazy => ?_
  refine BoT.bind' (BoT.conseq (BoT.frame (hp.labs (CGoalL.pick (jmp0 yes) (jmp0 nuh)) region) (stabB_labsLt lazy))
    (fun g h => ⟨trivial, h⟩) (fun x g h => h)) fun nexCond => ?_
  exact boT_shutCopy nexCond lazy

/-- **`%6` at a `%next` goal, the forked arm** (`+fork`, the branches, `+sect`, the test at a hop):
nothing of the goal's tree is read, every label of the forked trees is new. -/
theorem runJO_sixNextForkC (cod : Bell → Option Bool) {rp rq rr : CGoalL S → List Nat → CM Map (NextL S)}
    (p : Nomm) (hp : RunJO rp) (hq : RunJO rq) (hr : RunJO rr) (laz : Lazy S) (th : Jmp) (region : List Nat)
    {P : Gen Map → Prop} :
    BoT P (sixNextForkC cod rp rq rr p laz th region) (fun nex g => LabsLt nex.laz g.bo ∧ JumpOver nex) := by
  unfold sixNextForkC
  refine BoT.bind' (BoT.any FB.re') fun rCond => BoT.bind' (boT_forkL _ rCond) fun x => ?_
  rcases x with ⟨g0, g1⟩
  have s01 := (stabB_labsLt (Map := Map) g0.laz).and (stabB_labsLt g1.laz)
  refine BoT.bind' (BoT.step FB.idM' s01) fun rid => BoT.bind' (BoT.step fb_getCond s01) fun cB => ?_
  refine BoT.bind' (BoT.conseq (BoT.frame (hr.labs (CGoalL.next g1.laz g1.th) _) (stabB_labsLt g0.laz))
    (fun g h => ⟨h.2, h.1⟩) (fun x g h => h)) fun nex1 => ?_
  have s2 := (stabB_labsLt (Map := Map) nex1.laz).and (stabB_labsLt g0.laz)
  refine BoT.bind' (BoT.step fb_getCond s2) fun cW => ?_
  refine BoT.bind' (BoT.conseq (BoT.frame (hq.labs (CGoalL.next g0.laz g0.th) _) (stabB_labsLt nex1.laz))
    (fun g h => ⟨h.2, h.1⟩) (fun x g h => h)) fun nex0 => ?_
  refine BoT.bind' (boT_sect nex0 nex1 _ _ _ _ _) fun x => ?_
  rcases x with ⟨lazy, yes, nuh⟩
  refine BoT.bind' (boT_liftPastFork cod lazy p) fun lazy => ?_
  refine BoT.bind' (BoT.step (fbT_emit _) (stabB_labsLt lazy)) fun o => ?_
  refine BoT.bind' (boT_lazyShut o lazy) fun lazy => ?_
  refine BoT.bind' (BoT.conseq (BoT.frame (hp.sureL _ (jmp0 o) region) (stabB_labsLt lazy)) (fun g h => ⟨h, h⟩)
    (fun x g h => h)) fun nexCond => ?_
  exact boT_copyL nexCond lazy

/-- **`%6` at a `%next` goal, the simple arm** (`+fork-sure`, the branches at sure goals, `+sect`,
the test at `%pick`). -/
theorem runJO_sixNextSimpleC (cod : Bell → Option Bool) {rp rq rr : CGoalL S → List Nat → CM Map (NextL S)}
    (p : Nomm) (hp : RunJO rp) (hq : RunJO rq) (hr : RunJO rr) (laz : Lazy S) (th : Jmp) (region : List Nat)
    {P : Gen Map → Prop} :
    BoT P (sixNextSimpleC cod rp rq rr p laz th region) (fun nex g => LabsLt nex.laz g.bo ∧ JumpOver nex) := by
  unfold sixNextSimpleC
  refine BoT.bind' (BoT.any FB.oo') fun o0 => BoT.bind' (BoT.any FB.oo') fun o1 =>
    BoT.bind' (BoT.any (fb_forkSure _ trivial trivial)) fun x => ?_
  rcases x with ⟨s0, s1⟩
  refine BoT.bind' (BoT.any FB.idM') fun rid => BoT.bind' (BoT.any fb_getCond) fun cB => ?_
  refine BoT.bind' (hr.sureL s1 (jmp0 o1) _) fun nex1 => ?_
  refine BoT.bind' (BoT.step fb_getCond (stabB_labsLt nex1.laz)) fun cW => ?_
  refine BoT.bind' (BoT.conseq (BoT.frame (hq.sureL s0 (jmp0 o0) _) (stabB_labsLt nex1.laz)) (fun g h => ⟨h, h⟩)
    (fun x g h => h)) fun nex0 => ?_
  refine BoT.bind' (boT_sect nex0 nex1 _ _ _ _ _) fun x => ?_
  rcases x with ⟨lazy, yes, nuh⟩
  refine BoT.bind' (boT_liftPastFork cod lazy p) fun lazy => ?_
  refine BoT.bind' (BoT.conseq (BoT.frame (hp.labs (CGoalL.pick (jmp0 yes) (jmp0 nuh)) region) (stabB_labsLt lazy))
    (fun g h => ⟨trivial, h⟩) (fun x g h => h)) fun nexCond => ?_
  exact boT_shutCopy nexCond lazy

/-- **`%6` at a `%next` goal**, by fuel: `+leap`'s rest and `copyAll` (the jump of the rest's run
kept when nothing is copied: the rest's labels are the goal's), `+kerf`, the two arms. -/
theorem runJO_sixNextLC (cod : Bell → Option Bool) {rp rq rr : CGoalL S → List Nat → CM Map (NextL S)}
    (p q r : Nomm) (hp : RunJO rp) (hq : RunJO rq) (hr : RunJO rr) : ∀ (fuel : Nat) (laz : Lazy S) (th : Jmp)
    (region : List Nat), BoT (fun g => LabsLt laz g.bo) (sixNextLC cod rp rq rr p q r fuel laz th region)
      (fun nex g => LabsLt nex.laz g.bo ∧ (JumpOver ⟨laz, th⟩ → JumpOver nex))
  | 0, laz, th, region => by rw [sixNextLC]; exact BoT.fail
  | fuel + 1, laz, th, region => by
    rw [sixNextLC]
    rcases hl : leap laz q r with _ | _ | ⟨rest, bys⟩
    · exact BoT.fail
    · refine BoT.ite' _ (BoT.ite' _ ?_ ?_) ?_
      · refine BoT.bind' (BoT.any (fb_kerf fun _ _ => trivial)) fun a => ?_
        rcases a with ⟨out, pro⟩
        exact BoT.conseq (runJO_sixNextLC cod p q r hp hq hr fuel _ (jmp0 out) region) (fun g _ => labsLt_ofSure _ _)
          (fun nex g h => ⟨h.1, fun _ => h.2 (jumpOver_ofSure _ _)⟩)
      · exact BoT.conseq (runJO_sixNextForkC cod p hp hq hr laz th region) (fun g h => h)
          (fun nex g h => ⟨h.1, fun _ => h.2⟩)
      · exact BoT.conseq (runJO_sixNextSimpleC cod p hp hq hr laz th region) (fun g h => h)
          (fun nex g h => ⟨h.1, fun _ => h.2⟩)
    · have hJ : JumpOver ⟨laz, th⟩ → JumpOver ⟨rest, th⟩ := fun hj => (Raw.leap_lab (Q := fun n => n < th.there) hl hj).1
      refine BoT.bind' (BoT.conseq (BoT.frame (runJO_sixNextLC cod p q r hp hq hr fuel rest th region)
        (F := fun g => ∀ b ∈ bys, LabsLt b g.bo) (fun g g' k h b hb => (h b hb).mono k))
        (fun g h => ⟨(Raw.leap_lab (Q := fun n => n < g.bo) hl h).1, (Raw.leap_lab (Q := fun n => n < g.bo) hl h).2⟩)
        (fun x g h => h)) fun nex => ?_
      exact BoT.conseq (BoT.frame (boT_copyAll nex bys) (stabB_const (JumpOver ⟨rest, th⟩ → JumpOver nex)))
        (fun g h => ⟨⟨h.1.1, h.2⟩, h.1.2⟩) (fun x g h => ⟨h.1.1, fun hj => h.1.2 (h.2 (hJ hj))⟩)

/-- **The direct call past `b-ned`**: the call block, the formula's run or none, `+past`, the
subject's run, `+copy`. -/
theorem runJO_callPathL (env : CallEnv) {rp rq : CGoalL S → List Nat → CM Map (NextL S)} (p q : Nomm)
    (hp : RunJO rp) (hq : RunJO rq) (b : Bell) (key : Option Noun) (bNed : NeedOrd) (goal : CGoalL S)
    (region : List Nat) {P : Gen Map → Prop} :
    BoT P (callPathL env rp rq p q b key bNed goal region) (fun nex g => LabsLt nex.laz g.bo ∧ JumpOver nex) := by
  unfold callPathL
  refine BoT.bind' (BoT.any (fb_needOrdAllocRegs _)) fun subNed =>
    BoT.bind' (BoT.any (fbT_callBlockL _ _ _ _)) fun cb => ?_
  exact BoT.conseq (boT_bin env.cod (P := fun _ => True)
    (BoT.ite' _ (BoT.pure' fun g _ => labsLt_ofSure _ _) (hq.sureL _ _ region)) hp p _ region)
    (fun g _ => ⟨trivial, labsLt_ofSure _ _⟩) (fun _ _ h => h)

/-- **The case `%2`**: the indirect call, the dropped call and the direct calls all end in `+copy`. -/
theorem runJO_callL (env : CallEnv) {rp rq : CGoalL S → List Nat → CM Map (NextL S)} (p q : Nomm)
    (info : Option (Bell × Option Noun)) (sup : Option Nomm) (hp : RunJO rp) (hq : RunJO rq) :
    RunJO (callL env rp rq p q info sup) := by
  intro goal region
  have post : ∀ (nex : NextL S) (g : Gen Map), LabsLt nex.laz g.bo ∧ JumpOver nex →
      LabsLt nex.laz g.bo ∧ (GoalJumpOver goal → JumpOver nex) := fun _ _ h => ⟨h.1, fun _ => h.2⟩
  unfold callL
  rcases info with _ | ⟨b, key⟩
  · refine BoT.bind' (BoT.any (fb_simpleNextL _)) fun nex => BoT.bind' (BoT.any (fb_kerf fun _ _ => trivial))
      fun a => ?_
    rcases a with ⟨out, pro⟩
    refine BoT.bind' (BoT.any FB.re') fun rSub => BoT.bind' (BoT.any FB.re') fun rFol =>
      BoT.bind' (BoT.any (fbT_emit _)) fun o => ?_
    exact BoT.conseq (boT_bin env.cod (P := fun _ => True) (hq.sureL _ _ region) hp p _ region)
      (fun g _ => ⟨trivial, labsLt_ofSure _ _⟩) post
  · dsimp only
    split
    · exact BoT.conseq (boT_bin env.cod (P := fun _ => True)
        (BoT.ite' _ (BoT.pure' fun g _ => labsLt_ofSure _ _) (hq.sureL _ _ region)) hp p _ region)
        (fun g _ => ⟨trivial, labsLt_ofSure _ _⟩) post
    · split
      · exact BoT.ite' _ BoT.fail (BoT.conseq (runJO_callPathL env p q hp hq _ _ _ goal region) (fun g h => h) post)
      · split
        · exact BoT.conseq (runJO_callPathL env p q hp hq _ _ _ goal region) (fun g h => h) post
        · exact BoT.fail
      · exact BoT.fail

/-! ## The induction -/

theorem outSure (s : Sure S) (j : Jmp) (b : Nat) (Q : Prop) :
    LabsLt (ofSure s) b ∧ (Q → JumpOver (⟨ofSure s, j⟩ : NextL S)) :=
  ⟨labsLt_ofSure s b, fun _ => jumpOver_ofSure s j⟩

/-- **The jump above the labels, at every run of `runLC`** (every nomm; no class premise): from a
goal whose labels lie below `bo`, the result's labels lie below `bo` and, when the goal's labels
lie below its jump (vacuous at `%done` and `%pick`), below the result's jump. -/
theorem runJO_runLC (env : CallEnv) : ∀ (nm : Nomm) (sup : Option Nomm), RunJO (S := S) (Map := Map) (runLC env sup nm)
  | Nomm.cons p q, sup, goal, region => by
    have ihp := runJO_runLC env p sup
    have ihq := runJO_runLC env q sup
    unfold runLC
    refine BoT.bind' (R := fun (goal' : CGoalL S) (g : Gen Map) => GoalLabsLt goal' g.bo) ?_ fun goal' => ?_
    · cases goal with
      | done =>
        exact BoT.bind' (BoT.any FB.re') fun r => BoT.bind' (BoT.any (fbT_emit _)) fun o =>
          BoT.pure' fun g _ => labsLt_ofSure _ _
      | next laz th => exact BoT.pure' fun g h => h
      | pick z o => exact BoT.pure' fun g h => h
    · cases goal' with
      | pick z o =>
        exact BoT.bind' (BoT.any (fbT_emit _)) fun o =>
          BoT.conseq (boT_bin env.cod (P := fun _ => True) (ihq.sureL _ _ region) ihp p _ region)
            (fun g _ => ⟨trivial, labsLt_ofSure _ _⟩) (fun nex g h => ⟨h.1, fun _ => h.2⟩)
      | done => exact BoT.fail
      | next laz th =>
        refine BoT.bind' (boT_splitL ⟨laz, th⟩) fun a => ?_
        rcases a with ⟨hed, tel, o⟩
        refine BoT.bind' (BoT.conseq (BoT.frame (boT_pastL env.cod ⟨hed, jmp0 o⟩ q region) (stabB_labsLt tel))
          (fun g h => h) (fun x g h => h)) fun nexh => ?_
        exact BoT.conseq (boT_bin env.cod (ihq.labs (CGoalL.next tel nexh.th) region) ihp p nexh.laz region)
          (fun g h => ⟨h.2, h.1⟩) (fun nex g h => ⟨h.1, fun _ => h.2⟩)
  | Nomm.n0 ax, sup, goal, region => by
    unfold runLC
    refine BoT.ite' _ (BoT.conseq (boT_bombL _) (fun g h => h) (fun nex g h => ⟨h.1, fun _ => h.2⟩))
      (BoT.bind' (boT_simpleNextL goal) fun nex => BoT.ite' _ (BoT.pure' fun g h => h) ?_)
    cases hf : Lazy.fromL ax nex.laz with
    | none => exact BoT.fail
    | some laz =>
      exact BoT.pure' fun g h => ⟨Raw.fromL_lab (Q := fun n => n < g.bo) hf h.1,
        fun hg => Raw.fromL_lab (Q := fun n => n < nex.th.there) hf (h.2 hg)⟩
  | Nomm.n1 k, sup, goal, region => by
    unfold runLC
    cases goal with
    | done =>
      exact BoT.bind' (BoT.any FB.re') fun r => BoT.bind' (BoT.any (fbT_emit _)) fun o =>
        BoT.pure' fun g _ => outSure _ _ _ _
    | pick z o =>
      exact BoT.ite' _ (BoT.pure' fun g _ => outSure _ _ _ _) (BoT.ite' _ (BoT.pure' fun g _ => outSure _ _ _ _)
        (BoT.conseq (boT_bombL _) (fun g h => h) (fun nex g h => ⟨h.1, fun _ => h.2⟩)))
    | next laz th =>
      exact BoT.bind' (BoT.any (fb_medeL fun _ _ => trivial)) fun o => BoT.pure' fun g _ => outSure _ _ _ _
  | Nomm.n3 p, sup, goal, region => by
    have ih := runJO_runLC env p sup
    have tail : ∀ (s : Sure S) (j : Jmp) {P : Gen Map → Prop},
        BoT P (runLC env sup p (CGoalL.next (ofSure s) j) region)
          (fun nex g => LabsLt nex.laz g.bo ∧ (GoalJumpOver goal → JumpOver nex)) := fun s j =>
      BoT.conseq (ih.sure s j region) (fun _ h => h) (fun nex g h => ⟨h.1, fun _ => h.2⟩)
    unfold runLC
    cases goal with
    | pick z o =>
      exact BoT.bind' (BoT.any FB.re') fun r => BoT.bind' (BoT.any (fbT_emit _)) fun oc => tail _ _
    | done =>
      refine BoT.bind' (BoT.any fb_doneBlocks) fun a => ?_
      rcases a with ⟨o0, o1⟩
      exact BoT.bind' (BoT.any FB.re') fun r => BoT.bind' (BoT.any (fbT_emit _)) fun oc => tail _ _
    | next laz th =>
      refine BoT.ite' _ (ih _ _) (BoT.bind' (BoT.any (fbT_collapseLazyAtomL _)) fun a => ?_)
      rcases a with _ | ⟨r, o⟩
      · exact BoT.fail
      · refine BoT.bind' (BoT.any (fb_forl r o)) fun x => ?_
        rcases x with ⟨z, o'⟩
        exact BoT.bind' (BoT.any FB.re') fun r' => BoT.bind' (BoT.any (fbT_emit _)) fun oc => tail _ _
  | Nomm.n4 p, sup, goal, region => by
    have ih := runJO_runLC env p sup
    have tail : ∀ (s : Sure S) (j : Jmp) {P : Gen Map → Prop},
        BoT P (runLC env sup p (CGoalL.next (ofSure s) j) region)
          (fun nex g => LabsLt nex.laz g.bo ∧ (GoalJumpOver goal → JumpOver nex)) := fun s j =>
      BoT.conseq (ih.sure s j region) (fun _ h => h) (fun nex g h => ⟨h.1, fun _ => h.2⟩)
    unfold runLC
    cases goal with
    | done =>
      exact BoT.bind' (BoT.any FB.re') fun _ => BoT.bind' (BoT.any FB.re') fun arg =>
        BoT.bind' (BoT.any (fbT_emit _)) fun o => tail _ _
    | pick z o =>
      exact BoT.bind' (BoT.any FB.re') fun _ => BoT.bind' (BoT.any FB.re') fun arg =>
        BoT.bind' (BoT.any (fbT_emit _)) fun o => tail _ _
    | next laz th =>
      refine BoT.bind' (BoT.any (fbT_collapseLazyAtomL _)) fun a => ?_
      refine BoT.bind' (R := fun _ _ => True) ?_ fun x => ?_
      · cases a with
        | some x => exact BoT.pure' fun _ _ => trivial
        | none => exact BoT.bind' (BoT.any FB.re') fun r => BoT.ite' _ (BoT.pure' fun _ _ => trivial) BoT.fail
      · rcases x with ⟨pro, th'⟩
        exact BoT.bind' (BoT.any FB.re') fun arg => BoT.bind' (BoT.any (fbT_emit _)) fun o => tail _ _
  | Nomm.n5 p q, sup, goal, region => by
    have ihp := runJO_runLC env p sup
    have ihq := runJO_runLC env q sup
    unfold runLC
    refine BoT.bind' (BoT.any FB.re') fun rp => BoT.bind' (BoT.any FB.re') fun rq =>
      BoT.bind' (R := fun _ _ => True) ?_ fun o => ?_
    · cases goal with
      | pick z o => exact BoT.any (fbT_emit _)
      | done =>
        refine BoT.bind' (BoT.any fb_doneBlocks) fun a => ?_
        rcases a with ⟨o0, o1⟩
        exact BoT.any (fbT_emit _)
      | next laz th =>
        refine BoT.bind' (BoT.any (fbT_collapseLazyAtomL _)) fun a => ?_
        cases a with
        | none => exact BoT.ite' _ (BoT.any (fbT_emit _)) BoT.fail
        | some x =>
          rcases x with ⟨r, o⟩
          refine BoT.bind' (BoT.any (fb_forl r o)) fun x => ?_
          rcases x with ⟨z, o'⟩
          exact BoT.any (fbT_emit _)
    · exact BoT.conseq (boT_bin env.cod (P := fun _ => True) (ihq.sureL _ _ region) ihp p _ region)
        (fun g _ => ⟨trivial, labsLt_ofSure _ _⟩) (fun nex g h => ⟨h.1, fun _ => h.2⟩)
  | Nomm.n6 p q r, sup, goal, region => by
    have ihp := runJO_runLC env p sup
    have ihq := runJO_runLC env q sup
    have ihr := runJO_runLC env r sup
    unfold runLC
    cases goal with
    | next laz th => exact runJO_sixNextLC env.cod p q r ihp ihq ihr 3 laz th region
    | done =>
      exact BoT.conseq (runJO_sixOther env.cod p ihp ihq ihr CGoalL.done region) (fun g h => h)
        (fun nex g h => ⟨h.1, fun _ => h.2⟩)
    | pick z o =>
      exact BoT.conseq (runJO_sixOther env.cod p ihp ihq ihr (CGoalL.pick z o) region) (fun g h => h)
        (fun nex g h => ⟨h.1, fun _ => h.2⟩)
  | Nomm.n7 p q, sup, goal, region => by
    unfold runLC
    exact BoT.bind' (runJO_runLC env q (some p) goal region) fun nex =>
      BoT.conseq (BoT.frame (runJO_runLC env p sup nex.goal region) (stabB_const (GoalJumpOver goal → JumpOver nex)))
        (fun g h => ⟨h.1, h.2⟩) (fun r g h => ⟨h.1.1, fun hg => h.1.2 (h.2 hg)⟩)
  | Nomm.n10 a v q, sup, goal, region => by
    have ihv := runJO_runLC env v sup
    have ihq := runJO_runLC env q sup
    unfold runLC
    refine BoT.bind' (boT_simpleNextL goal) fun next => ?_
    refine BoT.bind' (BoT.conseq (boT_intoL next a) (fun g h => h.1) (fun x g h => h)) fun x => ?_
    rcases x with ⟨don, rec, o⟩
    refine BoT.bind' (BoT.conseq (BoT.frame (boT_pastL env.cod ⟨rec, jmp0 o⟩ v region) (stabB_labsLt don))
      (fun g h => ⟨h.2, h.1⟩) (fun x g h => h)) fun nexR => ?_
    exact BoT.conseq (boT_bin env.cod (ihv.labs (CGoalL.next don nexR.th) region) ihq q nexR.laz region)
      (fun g h => ⟨h.2, h.1⟩) (fun nex g h => ⟨h.1, fun _ => h.2⟩)
  | Nomm.n2 p q info, sup, goal, region => by
    unfold runLC
    exact runJO_callL env p q info sup (runJO_runLC env p sup) (runJO_runLC env q sup) goal region
  | Nomm.n11s _ _ _, sup, goal, region => by unfold runLC; exact BoT.fail
  | Nomm.n11d _ _ _ _, sup, goal, region => by unfold runLC; exact BoT.fail
  | Nomm.n12 _ _, sup, goal, region => by unfold runLC; exact BoT.fail
  | Nomm.mean _ _ _ _ _, sup, goal, region => by unfold runLC; exact BoT.fail

/-- **The run under `%done` ends with its jump above every label** (`DirFragLabs`' jump part). -/
theorem jumpOver_done {env : CallEnv} {sup : Option Nomm} {nm : Nomm} {region : List Nat} {g g' : Gen Map}
    {nex : NextL S} (h : runLC env sup nm (CGoalL.done : CGoalL S) region g = some (nex, g')) : JumpOver nex :=
  ((runJO_runLC (Map := Map) env nm sup CGoalL.done region).app trivial h).2.2 trivial

/-- **The jump at no label** of the run under `%done`. -/
theorem jump_not_label_done {env : CallEnv} {sup : Option Nomm} {nm : Nomm} {region : List Nat}
    {g g' : Gen Map} {nex : NextL S} (h : runLC env sup nm (CGoalL.done : CGoalL S) region g = some (nex, g')) :
    nex.th.there ∉ (entries nex.laz).map Prod.fst := fun hm => by
  obtain ⟨e, he, heq⟩ := List.mem_map.mp hm
  have := jumpOver_done h e he
  omega

#check @runJO_runLC
#check @jumpOver_done
#check @jump_not_label_done
#check @Fresh2.app
#check @Fresh2.cons
#check @forkLoop_fresh
#check @forkL_fresh
