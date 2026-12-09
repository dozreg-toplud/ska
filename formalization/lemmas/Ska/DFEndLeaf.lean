import lemmas.Ska.DFEndTail
import lemmas.Ska.DFEndFork

/-! # `DFG` through `leaf` (track O51u, first part)

The field `leaf` runs `%0 ax` at any goal or `%1 k` at a goal with no tree.  Here `%0 ax` with `ax ≠ 0`:
`+simple-next` (`dfG_simpleNext`), then the axis's subtree of the goal's lazy (`fromL`, the tree registers per label
kept: `dfG_fromL`).  OPEN: `%0 0` and `%1 k` at `%done` (a bomb block, an `imm` block after `+re`: `dfGS_tail` with
`sur := bunt`, its record `TailRun` NOT executed at those sites), `%1 k` at `%pick` (one target dropped, no block). -/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization
namespace SkaModel
namespace Raw
open Nock Opt Comp Lazy

variable {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map] [HoonMapKeys Map]

/-- **`leaf` at `%0 ax`, `ax ≠ 0`, keeps `DFG` and `DFSide`** (track O51u; O51v: with `DFSide`): `dfG_simpleNext` (its premises: no rider at
`%done`, the soft entries' structural facts at `%done`; track DF2: `hent`, the targets entries, is gone), then
`dfG_fromL` unless `ax = 1`. -/
theorem dfGS_leafAxis [MapKeys Map] {Γ : Type} [GMark Γ] (env : CallEnv) (sup : Option Nomm) (ax : Nat) (goal : CGoalL S)
    (region : List Nat) (R : List (Lazy S)) (γ : Γ) (Gs : List (GEl S Γ)) (hax : ax ≠ 0) (hg : GoalJ NoA goal)
    (s : GenSf Map) (x : NextL S) (s' : GenSf Map)
    (e : liftS (runLC env sup (Nomm.n0 ax) goal region : CM Map (NextL S)) s = some (x, s'))
    (D : DFG ((goal, R, γ) :: Gs) s) (St : DFSide ((goal, R, γ) :: Gs) s) (hR : goal = CGoalL.done → R = [])
    (hss : goal = CGoalL.done → ∀ p c, HoonMap.get s.soft p = some c → ∃ t, SoftSese s.g.blocks t p c) :
    DFG ((x.goal, R, γ) :: Gs) s' ∧ DFSide ((x.goal, R, γ) :: Gs) s' := by
  obtain ⟨g', e', rfl⟩ := liftS_some e
  simp only [runLC, runLCG, runLCX, hax, if_false] at e'
  obtain ⟨nex, g1, e1, e2⟩ := bind_some e'
  have e1' : liftS (simpleNextL goal : CM Map (NextL S)) s = some (nex, ⟨g1, s.soft⟩) := by
    unfold liftS; rw [e1]; rfl
  obtain ⟨D1, St1⟩ := dfGS_simpleNext goal R γ Gs hg s nex ⟨g1, s.soft⟩ e1' D St hR hss
  by_cases h1 : ax = 1
  · simp only [h1, if_true, pure, Option.some.injEq, Prod.mk.injEq] at e2
    obtain ⟨rfl, rfl⟩ := e2
    exact ⟨D1, St1⟩
  · simp only [h1, if_false] at e2
    cases hf : fromL ax nex.laz with
    | none => rw [hf] at e2; cases e2
    | some laz =>
      rw [hf] at e2
      simp only [pure, Option.some.injEq, Prod.mk.injEq] at e2
      obtain ⟨rfl, rfl⟩ := e2
      exact ⟨dfG_fromL (th := nex.th) hf D1, St1.congr (stackEq_fromL (laz := nex.laz) (th := nex.th) hf)⟩

#check @dfGS_leafAxis
#print axioms dfGS_leafAxis

/-! ## The rest of `leaf` (track O51v): the bomb, the constant at `%done`, the loobean at `%pick` -/

/-- **A bomb block keeps `DFG` and `DFSide`** (track O51v; `leaf` at `%0 0`, and `%1 k` at `%pick` when `k` is no
loobean): `bombL` is `dfGS_tail` at the block `⟨[], [], %bom miss⟩` with the bunt need and no new rider, under its
ONE premise `TailRun` (KIND: run fact; EXECUTED at all 180 `%0 0` bombs of the registered compiles and the
witnesses, scratch `track-o51/v/v4.lean`, in `TailRun`'s old form (track DF2 restated it: no `hent`, no `hjt`), its
`drop` with the `OrphA` alternative (2 of 180); no `%1 k` bomb at `%pick` occurs there). -/
theorem dfGS_bomb [MapKeys Map] {Γ : Type} [GMark Γ] (miss : Option Nat) (G : CGoalL S) (R : List (Lazy S)) (γ : Γ)
    (Gs : List (GEl S Γ)) (s : GenSf Map) (x : NextL S) (s' : GenSf Map)
    (e : liftS (bombL miss : CM Map (NextL S)) s = some (x, s'))
    (D : DFG ((G, R, γ) :: Gs) s) (St : DFSide ((G, R, γ) :: Gs) s) (B : DFBare ((G, R, γ) :: Gs) s)
    (T : TailRun ((G, R, γ) : GEl S Γ) (CGoalL.next (ofSure Sure.bunt) (jmp0 s.g.bo), R, γ) Gs s
      ⟨[], [], Termin.bom miss⟩) :
    DFG ((x.goal, R, γ) :: Gs) s' ∧ DFSide ((x.goal, R, γ) :: Gs) s' := by
  obtain ⟨g', e', rfl⟩ := liftS_some e
  unfold bombL at e'
  obtain ⟨o, g1, e1, e2⟩ := bind_some e'
  have e1' : liftS (emit ⟨[], [], Termin.bom miss⟩ : CM Map Nat) s = some (o, ⟨g1, s.soft⟩) := by
    unfold liftS; rw [e1]; rfl
  simp only [pure, Option.some.injEq, Prod.mk.injEq] at e2
  obtain ⟨rfl, rfl⟩ := e2
  obtain ⟨D1, St1⟩ := dfGS_tail ⟨[], [], Termin.bom miss⟩ (fun _ => Sure.bunt) (fun _ => []) G R γ Gs rfl
    (fun j hj => by simp [getJmps] at hj) s o _ e1' D St B T
  exact ⟨D1, St1⟩

/-- **`leaf` at `%0 0` keeps `DFG` and `DFSide`** (track O51v): `dfGS_bomb` at the goal's target as the miss. -/
theorem dfGS_leafBomb [MapKeys Map] {Γ : Type} [GMark Γ] (env : CallEnv) (sup : Option Nomm) (goal : CGoalL S)
    (region : List Nat) (R : List (Lazy S)) (γ : Γ) (Gs : List (GEl S Γ)) (s : GenSf Map)
    (T : TailRun ((goal, R, γ) : GEl S Γ) (CGoalL.next (ofSure Sure.bunt) (jmp0 s.g.bo), R, γ) Gs s
      ⟨[], [], Termin.bom (match goal with | CGoalL.next _ th => some th.there | _ => Option.none)⟩)
    (x : NextL S) (s' : GenSf Map)
    (e : liftS (runLC env sup (Nomm.n0 0) goal region : CM Map (NextL S)) s = some (x, s'))
    (D : DFG ((goal, R, γ) :: Gs) s) (St : DFSide ((goal, R, γ) :: Gs) s) (B : DFBare ((goal, R, γ) :: Gs) s) :
    DFG ((x.goal, R, γ) :: Gs) s' ∧ DFSide ((x.goal, R, γ) :: Gs) s' := by
  simp only [runLC, runLCG, runLCX, ↓reduceIte] at e
  cases goal <;> exact dfGS_bomb _ _ R γ Gs s x s' e D St B T

/-- **`TailRun` of a bomb block, from the family and the fact `drop`** (track DF3): the block `⟨[], [], %bom miss⟩`
defines nothing, reads nothing, jumps nowhere; the new top `%next bunt` holds only the riders, whose roots sat at a
target of the old goal (a `%done` goal has no rider, `DFBare.bare`) and whose entries stay.  What is left is `drop`:
the entries of the old goal's tree (none at `%pick` and `%done`: `tailRun_bombNN`). -/
theorem tailRun_bomb {Γ : Type} [GMark Γ] (miss : Option Nat) {G : CGoalL S} {R : List (Lazy S)} {γ : Γ}
    {Gs : List (GEl S Γ)} {s : GenSf Map} (D : DFG ((G, R, γ) :: Gs) s) (B : DFBare ((G, R, γ) :: Gs) s)
    (hdrop : ∀ x q, TW (gTree G) x q → x ∉ gTgts G →
      TW (elEs ((CGoalL.next (ofSure Sure.bunt) (jmp0 s.g.bo), R, γ) : GEl S Γ)) x q ∨
      (∀ e ∈ Gs, UnM e → ∀ t ∈ gTgts e.1, ¬ RFrom s.g.blocks t x) ∨
      OrphA ((CGoalL.next (ofSure Sure.bunt) (jmp0 s.g.bo), R, γ) :: Gs)
        { s.g with re := s.g.re, bo := s.g.bo + 1,
                   blocks := HoonMap.put s.g.blocks s.g.bo ⟨[], [], Termin.bom miss⟩ } s.soft q ∨
      DefAt s x q) :
    TailRun ((G, R, γ) : GEl S Γ) (CGoalL.next (ofSure Sure.bunt) (jmp0 s.g.bo), R, γ) Gs s
      ⟨[], [], Termin.bom miss⟩ := by
  have hnd : ∀ d, d ∉ blockDefs (⟨[], [], Termin.bom miss⟩ : Blob) := fun d hd => by
    rcases mem_blockDefs.mp hd with h | h
    · cases h
    · obtain ⟨op, hop, -⟩ := mem_defsOf.mp h
      cases hop
  have hreg : ∀ q, TW (elEs ((CGoalL.next (ofSure Sure.bunt) (jmp0 s.g.bo), R, γ) : GEl S Γ)) s.g.bo q →
      ∃ x, TW (elEs ((G, R, γ) : GEl S Γ)) x q := fun q hq => by
    rcases tw_elEs_iff.mp hq with h | ⟨l, hl, ⟨-, hq'⟩ | hq'⟩
    · exact absurd h tw_bunt_nil
    · cases hG : G with
      | done =>
        have hR := B.bare (G, R, γ) (List.mem_cons_self ..) hG
        have hR' : R = [] := hR
        rw [hR'] at hl; cases hl
      | next laz th =>
        exact ⟨th.there, tw_elEs_iff.mpr (Or.inr ⟨l, hl, Or.inl ⟨List.mem_singleton_self _, hq'⟩⟩)⟩
      | pick y n =>
        exact ⟨y.there, tw_elEs_iff.mpr (Or.inr ⟨l, hl, Or.inl ⟨List.mem_cons_self .., hq'⟩⟩)⟩
    · exact ⟨_, tw_elEs_iff.mpr (Or.inr ⟨l, hl, Or.inr hq'⟩)⟩
  refine ⟨fun d hd => absurd hd (hnd d), fun d hd => absurd hd (hnd d), fun z hz => ?_, fun q hq => Or.inl (hreg q hq),
    fun j hj => ?_, hdrop, tailHeld_of D (fun d hd => absurd hd (hnd d)) hreg⟩
  · exfalso
    obtain ⟨-, h | ⟨-, hf⟩⟩ := hz
    · exact not_opsRF_of_reads _ (fun op hop => by cases hop) z h
    · simp [finRegs] at hf
  · simp [getJmps] at hj

/-- **`TailRun` of a bomb block at a goal that is no `%next`, from the family** (track DF3; was part of the premise
`LeafRun`): the goal has no tree, so nothing is dropped. -/
theorem tailRun_bombNN {Γ : Type} [GMark Γ] (miss : Option Nat) {G : CGoalL S} {R : List (Lazy S)} {γ : Γ}
    {Gs : List (GEl S Γ)} {s : GenSf Map} (D : DFG ((G, R, γ) :: Gs) s) (B : DFBare ((G, R, γ) :: Gs) s)
    (hG : ∀ laz th, G ≠ CGoalL.next laz th) :
    TailRun ((G, R, γ) : GEl S Γ) (CGoalL.next (ofSure Sure.bunt) (jmp0 s.g.bo), R, γ) Gs s
      ⟨[], [], Termin.bom miss⟩ :=
  tailRun_bomb miss D B fun x q hq _ => by
    exfalso
    obtain ⟨p, hp, -⟩ := hq
    cases G with
    | next laz th => exact hG laz th rfl
    | pick y n => simp [gTree] at hp
    | done => simp [gTree] at hp

#check @tailRun_bomb
#check @tailRun_bombNN
#print axioms tailRun_bombNN

/-- **`TailRun` of the `imm` block at `%done`, from the family** (track DF3; was the premise `LeafRun.imm`): after
`+re` the block `⟨[], [imm k r], %don r⟩` defines the fresh register `r` (no key: every original is below the old
`re`; read by no block: every read is below the old `re`, so `Untouched`), reads nothing first, jumps nowhere; the
goal `%done` has no tree and no rider (`DFBare.bare`), so the new top has no register and nothing is dropped. -/
theorem tailRun_imm [MapKeys Map] {Γ : Type} [GMark Γ] (k : Noun) {R : List (Lazy S)} {γ : Γ} {Gs : List (GEl S Γ)}
    {s : GenSf Map} (D : DFG ((CGoalL.done, R, γ) :: Gs) s) (St : DFSide ((CGoalL.done, R, γ) :: Gs) s)
    (B : DFBare ((CGoalL.done, R, γ) :: Gs) s) :
    TailRun ((CGoalL.done, R, γ) : GEl S Γ) (CGoalL.next (ofSure Sure.bunt) (jmp0 s.g.bo), R, γ) Gs
      ⟨{ s.g with re := s.g.re + 1 }, s.soft⟩ ⟨[], [Pole.imm k s.g.re], Termin.don s.g.re⟩ := by
  have hR : R = [] := B.bare (CGoalL.done, R, γ) (List.mem_cons_self ..) rfl
  subst hR
  have hnk : HoonMap.get s.g.cond s.g.re = Option.none := by
    cases hc : HoonMap.get s.g.cond s.g.re with
    | none => rfl
    | some p =>
      have h1 := St.cond s.g.re p.1 p.2 hc
      have h2 := D.unp s.g.re (Or.inl (Nat.le_refl _))
      have h3 : unproxy s.g.cond s.g.re = p.1 := by simp [unproxy, hc]
      omega
  have hdefs : ∀ d, d ∈ blockDefs (⟨[], [Pole.imm k s.g.re], Termin.don s.g.re⟩ : Blob) → d = s.g.re := fun d hd => by
    rcases mem_blockDefs.mp hd with h | h
    · cases h
    · obtain ⟨op, hop, hd'⟩ := mem_defsOf.mp h
      rw [List.mem_singleton.mp hop] at hd'
      exact (Option.some.inj hd').symm
  have hU : Untouched (⟨{ s.g with re := s.g.re + 1 }, s.soft⟩ : GenSf Map) s.g.re :=
    ⟨hnk, fun r w l hc => Nat.ne_of_lt (St.cond r w l hc), fun x b hb hrf =>
      Nat.lt_irrefl _ (St.ment x b s.g.re hb (Or.inl hrf))⟩
  have hno : ∀ q, ¬ TW (elEs ((CGoalL.next (ofSure Sure.bunt) (jmp0 s.g.bo), ([] : List (Lazy S)), γ) : GEl S Γ))
      s.g.bo q := fun q hq => by
    rcases tw_elEs_iff.mp hq with h | ⟨l, hl, -⟩
    · exact tw_bunt_nil h
    · cases hl
  refine ⟨fun d hd => ?_, fun d hd => ?_, fun z hz => ?_, fun q hq => ?_, fun j hj => ?_, fun x q hq => ?_,
    fun a ha z hz => ⟨fun h => ?_, hno z⟩⟩
  rotate_right
  · rw [hdefs z h] at hz
    exact Nat.lt_irrefl _ (D.hold a ha _ hz).1
  · rw [hdefs d hd]; exact hU.noLive
  · rw [hdefs d hd]; exact ⟨Nat.lt_succ_self _, hnk⟩
  · exfalso
    obtain ⟨-, h | ⟨hnd, hf⟩⟩ := hz
    · exact not_opsRF_of_reads _ (fun op hop => by
        rw [List.mem_singleton.mp hop]
        exact List.eq_nil_iff_forall_not_mem.mpr fun r => reads_imm) z h
    · simp only [finRegs, List.mem_singleton] at hf
      exact hnd (mem_defsOf.mpr ⟨_, List.mem_singleton_self _, by rw [hf]; rfl⟩)
  · exfalso
    rcases tw_elEs_iff.mp hq with h | ⟨l, hl, -⟩
    · exact tw_bunt_nil h
    · cases hl
  · simp [getJmps] at hj
  · obtain ⟨p, hp, -⟩ := hq
    simp [gTree] at hp

#check @tailRun_imm
#print axioms tailRun_imm

/-- **`leaf` at `%1 k` on `%done` keeps `DFG` and `DFSide`** (track O51v): `+re`, then the block
`⟨[], [imm k r], %don r⟩` (`dfGS_tail` after `+re`: `DFG.of_reLe`, `DFSide.of_same`), the bunt need at it, no new
rider.  ONE premise `TailRun` after `+re` (KIND: run fact; EXECUTED at all 38 such blocks, scratch
`track-o51/v/v1.lean`). -/
theorem dfGS_leafImm [MapKeys Map] {Γ : Type} [GMark Γ] (env : CallEnv) (sup : Option Nomm) (k : Noun) (region : List Nat)
    (R : List (Lazy S)) (γ : Γ) (Gs : List (GEl S Γ)) (s : GenSf Map) (x : NextL S) (s' : GenSf Map)
    (e : liftS (runLC env sup (Nomm.n1 k) CGoalL.done region : CM Map (NextL S)) s = some (x, s'))
    (D : DFG ((CGoalL.done, R, γ) :: Gs) s) (St : DFSide ((CGoalL.done, R, γ) :: Gs) s)
    (B : DFBare ((CGoalL.done, R, γ) :: Gs) s)
    (T : TailRun ((CGoalL.done, R, γ) : GEl S Γ) (CGoalL.next (ofSure Sure.bunt) (jmp0 s.g.bo), R, γ) Gs
      ⟨{ s.g with re := s.g.re + 1 }, s.soft⟩ ⟨[], [Pole.imm k s.g.re], Termin.don s.g.re⟩) :
    DFG ((x.goal, R, γ) :: Gs) s' ∧ DFSide ((x.goal, R, γ) :: Gs) s' := by
  obtain ⟨g', e', rfl⟩ := liftS_some e
  simp only [runLC, runLCG, runLCX] at e'
  obtain ⟨r, g1, e1, e2⟩ := bind_some e'
  obtain ⟨rfl, rfl⟩ := re_eq e1
  obtain ⟨o, g2, e3, e4⟩ := bind_some e2
  have e3' : liftS (emit ⟨[], [Pole.imm k s.g.re], Termin.don s.g.re⟩ : CM Map Nat)
      ⟨{ s.g with re := s.g.re + 1 }, s.soft⟩ = some (o, ⟨g2, s.soft⟩) := by
    unfold liftS; rw [e3]; rfl
  simp only [pure, Option.some.injEq, Prod.mk.injEq] at e4
  obtain ⟨rfl, rfl⟩ := e4
  have D1 := D.of_reLe (s' := ⟨{ s.g with re := s.g.re + 1 }, s.soft⟩) rfl rfl rfl (Nat.le_succ _)
  have St1 := St.of_same (s' := ⟨{ s.g with re := s.g.re + 1 }, s.soft⟩) rfl rfl rfl (Nat.le_succ _) rfl rfl
  obtain ⟨D2, St2⟩ := dfGS_tail ⟨[], [Pole.imm k s.g.re], Termin.don s.g.re⟩ (fun _ => Sure.bunt) (fun _ => [])
    CGoalL.done R γ Gs rfl (fun j hj => by simp [getJmps] at hj) _ o _ e3' D1 St1
    (B.same B.bare (fun h => h) fun p c hc => ⟨c, hc⟩) T
  exact ⟨D2, St2⟩

/-- **`DFOrph` at a stack that lost registers at labels the run will not see** (track DF5): the trees of `Gs'` are
within those of `Gs` (`hv`), and a register of `Gs` at `z` that `Gs'` lost is at a label that no target of an unmarked
element of `Gs'` is or reaches (`hl`): from such a target the liveness with the new kills is the liveness with the
old ones (`LiveK.mono_on`), so the old alternatives give the new ones. -/
theorem DFOrph.lose {Γ : Type} [GMark Γ] {Gs Gs' : List (GEl S Γ)} {s : GenSf Map} (h : DFOrph Gs s)
    (hv : ∀ z r, r ∈ elsV Gs' z → r ∈ elsV Gs z)
    (hl : ∀ z r, r ∈ elsV Gs z → r ∈ elsV Gs' z ∨ ∀ e' ∈ Gs', UnM e' → ∀ t ∈ gTgts e'.1, ¬ RFrom s.g.blocks t z)
    (hu : ∀ e' ∈ Gs', UnM e' → ∀ t ∈ gTgts e'.1, ∃ e ∈ Gs, UnM e ∧ t ∈ gTgts e.1)
    (hp : ∀ e ∈ Gs, PendE e → ∀ t ∈ gTgts e.1, ∃ e' ∈ Gs', PendE e' ∧ t ∈ gTgts e'.1) : DFOrph Gs' s := by
  intro bl hpo e' he' t ht' hm' z hl0
  obtain ⟨e, he0, hm, hte⟩ := hu e' he' hm' t ht'
  have hlo : LiveK (mapVals (augBlob (keysTo s.g.cond)) bl) (fun x y => unproxy s.g.cond y ∈ elsV Gs x) t z :=
    hl0.mono_on fun x hx hk => (hl x _ hk).elim id fun hn =>
      absurd (rFrom_of_fin (fun k => (fin_augPost hpo k).symm) hx) (hn e' he' hm' t ht')
  rcases h bl hpo e he0 t hte hm z hlo with h1 | ⟨hk, e2, he2, t2, ht2, hn, hr, hl2⟩
  · exact Or.inl ⟨h1.1, h1.2.1, fun x => ⟨fun hm => (h1.2.2 x).1 (hv x _ hm), (h1.2.2 x).2⟩⟩
  · obtain ⟨e3, he3, hp3, ht3⟩ := hp e2 he2 hn t2 ht2
    exact Or.inr ⟨hk, e3, he3, t2, ht3, hp3, hr, hl2.mono fun x y hy => hv x _ hy⟩

/-- **`%1 0` / `%1 1` at `%pick y n` keeps `DFG` and `DFSide`** (track O51v; a law at one state, no block): the
goal becomes `%next bunt kp` at the kept target and the other target `dr` is dropped.  Track DF5: NO premise.  The
former premise `PickDrop` ("the dropped target is the kept one or a target of the rest that kills there what the old
top killed") is FALSE (EXECUTED, scratch `track-df5/mk7.py`, lines `PK2` of `t7r.log`: at 1400 of the 2652 such steps
of 1500 random nomms, and at `[6 [1 0] [0 2] [0 3]]`, the dropped target is neither; at the registered compiles and
the witnesses it holds, 30 of 30).  What holds (0 failures there): the riders' root registers that are no longer
killed at `dr` sit at a label that no target of an unmarked element of the new stack is or reaches: the top has a
register, so no target of an unmarked element of the rest is or reaches `dr` (`DFG.apart`), and the kept target does
not reach the dropped one (`DFSelf`).  So `DFOrph.lose`; the rest reads smaller trees and fewer targets. -/
theorem dfGS_pickKeep {Γ : Type} [GMark Γ] (y n kp dr : Jmp) (R : List (Lazy S)) (γ : Γ) (Gs : List (GEl S Γ))
    (s : GenSf Map) (hk : (kp = y ∧ dr = n) ∨ (kp = n ∧ dr = y))
    (D : DFG ((CGoalL.pick y n, R, γ) :: Gs) s) (St : DFSide ((CGoalL.pick y n, R, γ) :: Gs) s) :
    DFG ((CGoalL.next (ofSure Sure.bunt) kp, R, γ) :: Gs) s ∧
      DFSide ((CGoalL.next (ofSure Sure.bunt) kp, R, γ) :: Gs) s := by
  have hgt : gTgts (CGoalL.pick y n : CGoalL S) = [y.there, n.there] := rfl
  have hgn : gTgts (CGoalL.next (ofSure (Sure.bunt : Sure S)) kp) = [kp.there] := rfl
  have hkm : kp.there ∈ gTgts (CGoalL.pick y n : CGoalL S) := by
    rcases hk with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> simp [hgt]
  have hdr : dr.there ∈ gTgts (CGoalL.pick y n : CGoalL S) := by
    rcases hk with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> simp [hgt]
  have hdm : ∀ t ∈ gTgts (CGoalL.pick y n : CGoalL S), t = kp.there ∨ t = dr.there := by
    intro t ht
    rw [hgt] at ht
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at ht
    rcases hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ht
    · exact ht.symm
  have hkn : kp.there ∈ gTgts (CGoalL.next (ofSure (Sure.bunt : Sure S)) kp) := by
    rw [hgn]; exact List.mem_singleton_self _
  have hmk : UnM ((CGoalL.pick y n, R, γ) : GEl S Γ) := D.top _ rfl
  have htk : ∀ t ∈ gTgts ((CGoalL.next (ofSure Sure.bunt) kp, R, γ) : GEl S Γ).1,
      t ∈ gTgts ((CGoalL.pick y n, R, γ) : GEl S Γ).1 := fun t ht => by
    have h' : t = kp.there := List.mem_singleton.mp ht
    rw [h']; exact hkm
  -- the new top's trees are the old top's, per label
  have hv0 : ∀ z r, TW (elEs ((CGoalL.next (ofSure Sure.bunt) kp, R, γ) : GEl S Γ)) z r →
      TW (elEs ((CGoalL.pick y n, R, γ) : GEl S Γ)) z r := fun z r h => by
    rcases tw_elEs_iff.mp h with h | ⟨l, hl, ⟨hz, hq⟩ | hq⟩
    · exact absurd h tw_bunt_nil
    · rw [hgn, List.mem_singleton] at hz; subst hz
      exact tw_elEs_iff.mpr (Or.inr ⟨l, hl, Or.inl ⟨hkm, hq⟩⟩)
    · exact tw_elEs_iff.mpr (Or.inr ⟨l, hl, Or.inr hq⟩)
  have hsub : ∀ z r, r ∈ elsV ((CGoalL.next (ofSure Sure.bunt) kp, R, γ) :: Gs) z →
      r ∈ elsV ((CGoalL.pick y n, R, γ) :: Gs) z := fun z r h =>
    (mem_elsV_cons.mp h).elim (fun h => mem_elsV_cons.mpr (Or.inl (hv0 z r h))) fun h => mem_elsV_cons.mpr (Or.inr h)
  -- a register the new stack lost is a rider's root register at the dropped target
  have hlose : ∀ z r, r ∈ elsV ((CGoalL.pick y n, R, γ) :: Gs) z →
      r ∈ elsV ((CGoalL.next (ofSure Sure.bunt) kp, R, γ) :: Gs) z ∨
        (z = dr.there ∧ dr.there ≠ kp.there ∧ TW (elEs ((CGoalL.pick y n, R, γ) : GEl S Γ)) z r) := fun z r h => by
    rcases mem_elsV_cons.mp h with h0 | h0
    · rcases tw_elEs_iff.mp h0 with h1 | ⟨l, hl, ⟨hz, hq⟩ | hq⟩
      · obtain ⟨p, hp, -⟩ := h1; simp [gTree] at hp
      · rcases hdm z hz with rfl | rfl
        · exact Or.inl (mem_elsV_cons.mpr (Or.inl (tw_elEs_iff.mpr (Or.inr ⟨l, hl, Or.inl ⟨hkn, hq⟩⟩))))
        · by_cases hsame : dr.there = kp.there
          · rw [hsame]
            exact Or.inl (mem_elsV_cons.mpr (Or.inl (tw_elEs_iff.mpr (Or.inr ⟨l, hl, Or.inl ⟨hkn, hq⟩⟩))))
          · exact Or.inr ⟨rfl, hsame, h0⟩
      · exact Or.inl (mem_elsV_cons.mpr (Or.inl (tw_elEs_iff.mpr (Or.inr ⟨l, hl, Or.inr hq⟩))))
    · exact Or.inl (mem_elsV_cons.mpr (Or.inr h0))
  have hnr : ∀ z r, r ∈ elsV ((CGoalL.pick y n, R, γ) :: Gs) z →
      r ∈ elsV ((CGoalL.next (ofSure Sure.bunt) kp, R, γ) :: Gs) z ∨
        ∀ e' ∈ ((CGoalL.next (ofSure Sure.bunt) kp, R, γ) :: Gs : List (GEl S Γ)), UnM e' → ∀ t ∈ gTgts e'.1,
          ¬ RFrom s.g.blocks t z := fun z r h => by
    rcases hlose z r h with h1 | ⟨rfl, hne, hw⟩
    · exact Or.inl h1
    · refine Or.inr fun e' he' hu t ht => ?_
      rcases List.mem_cons.mp he' with rfl | he'
      · have h' : t = kp.there := List.mem_singleton.mp ht
        rw [h']
        exact (dfSelf_cons.mp D.apart.2).1 hmk dr.there hdr kp.there hkm hne
      · exact ((List.pairwise_cons.mp D.apart.1).1 e' he' hmk hu).1 ⟨_, _, hw⟩ dr.there hdr t ht
  have hv1 : ∀ z r, TW (elEs ((CGoalL.next (ofSure Sure.bunt) kp, R, γ) : GEl S Γ)) z r →
      ∃ z' r', TW (elEs ((CGoalL.pick y n, R, γ) : GEl S Γ)) z' r' := fun z r h => ⟨z, r, hv0 z r h⟩
  have M : MarkSub ((CGoalL.pick y n, R, γ) :: Gs) ((CGoalL.next (ofSure Sure.bunt) kp, R, γ) :: Gs) :=
    MarkSub.top1 hmk D.mk0 htk
  have htg : ∀ e' ∈ ((CGoalL.next (ofSure Sure.bunt) kp, R, γ) :: Gs : List (GEl S Γ)), ∀ t ∈ gTgts e'.1,
      ∃ e ∈ ((CGoalL.pick y n, R, γ) :: Gs : List (GEl S Γ)), t ∈ gTgts e.1 := fun e' he' t ht => by
    rcases List.mem_cons.mp he' with rfl | he'
    · exact ⟨_, List.mem_cons_self .., htk t ht⟩
    · exact ⟨e', List.mem_cons_of_mem _ he', ht⟩
  exact ⟨{ toDFSt := D.toDFSt.sub hsub htg
           orph := D.orph.lose hsub hnr (fun e' he' hu t ht => M.un e' he' t ht hu) M.pe
           apart := D.apart.top (fun _ => hmk) hv1 htk
           top := M.top D.top
           hold := D.hold.congr hsub M.held },
    { drop := St.drop, lab := St.lab, jmp := St.jmp
      tgt := fun e' he' t ht => by
        obtain ⟨e, he, hte⟩ := htg e' he' t ht
        exact St.tgt e he t hte
      vlt := fun z q hq => St.vlt z q (hq.imp_right (hsub z q))
      vbo := fun z q hz => ⟨(St.vbo z q hz).1, fun hm => (St.vbo z q hz).2 (hsub z q hm)⟩
      soft := St.soft, ment := St.ment, cond := St.cond, head := St.head }⟩

/-- **`leaf` at `%1 k` on `%pick y n` keeps `DFG` and `DFSide`** (track O51v): `%1 0` keeps `y` and `%1 1` keeps
`n` (`dfGS_pickKeep`, track DF5: NO premise); any other constant is a bomb (`dfGS_bomb`, premise
`TailRun`, NOT executed: no such step in the registered compiles and the witnesses). -/
theorem dfGS_leafPick [MapKeys Map] {Γ : Type} [GMark Γ] (env : CallEnv) (sup : Option Nomm) (k : Noun) (y n : Jmp)
    (region : List Nat) (R : List (Lazy S)) (γ : Γ) (Gs : List (GEl S Γ)) (s : GenSf Map) (x : NextL S)
    (s' : GenSf Map) (e : liftS (runLC env sup (Nomm.n1 k) (CGoalL.pick y n) region : CM Map (NextL S)) s = some (x, s'))
    (D : DFG ((CGoalL.pick y n, R, γ) :: Gs) s) (St : DFSide ((CGoalL.pick y n, R, γ) :: Gs) s)
    (B : DFBare ((CGoalL.pick y n, R, γ) :: Gs) s)
    (T : k ≠ A 0 → k ≠ A 1 → TailRun ((CGoalL.pick y n, R, γ) : GEl S Γ)
      (CGoalL.next (ofSure Sure.bunt) (jmp0 s.g.bo), R, γ) Gs s ⟨[], [], Termin.bom Option.none⟩) :
    DFG ((x.goal, R, γ) :: Gs) s' ∧ DFSide ((x.goal, R, γ) :: Gs) s' := by
  by_cases hk0 : k = A 0
  · obtain ⟨g', e', rfl⟩ := liftS_some e
    simp only [runLC, runLCG, runLCX, hk0, ↓reduceIte, pure, Option.some.injEq, Prod.mk.injEq] at e'
    obtain ⟨rfl, rfl⟩ := e'
    exact dfGS_pickKeep y n y n R γ Gs s (Or.inl ⟨rfl, rfl⟩) D St
  · by_cases hk1 : k = A 1
    · obtain ⟨g', e', rfl⟩ := liftS_some e
      simp only [runLC, runLCG, runLCX, hk0, hk1, ↓reduceIte, pure, Option.some.injEq, Prod.mk.injEq] at e'
      obtain ⟨rfl, rfl⟩ := e'
      exact dfGS_pickKeep y n n y R γ Gs s (Or.inr ⟨rfl, rfl⟩) D St
    · simp only [runLC, runLCG, runLCX, hk0, hk1, ↓reduceIte] at e
      exact dfGS_bomb Option.none _ R γ Gs s x s' e D St B (T hk0 hk1)

#check @dfGS_bomb
#check @dfGS_leafBomb
#check @dfGS_leafImm
#check @DFOrph.lose
#check @dfGS_pickKeep
#check @dfGS_leafPick
#print axioms dfGS_bomb
#print axioms dfGS_leafBomb
#print axioms dfGS_leafImm
#print axioms dfGS_pickKeep
#print axioms dfGS_leafPick

/-! ## The field `hleaf` of `kuStepsGS_of` at `DFG ∧ DFSide` (track O51v) -/

/-- **`leaf`'s facts at a step** (track O51v), each asked only of the operator it serves (track DF3: the part `axis`,
`dfGS_simpleNext`'s premises at `%0 ax`, `ax ≠ 0`, is GONE: `SimpleRun` is the family's clause `DFBare`,
`simpleRun_of`; the part `imm`, the `imm` block's `TailRun` at `%1 k` on `%done`, is GONE too: `tailRun_imm`; of the
bombs' `TailRun` only `drop` at a `%next` goal is left, the rest is `tailRun_bomb`, `tailRun_bombNN`); at
`%0 0` on `%next` the bomb's `drop` (the whole `TailRun` EXECUTED 180/180); at `%1 k`
on `%done` the `imm` block's `TailRun` after `+re` (EXECUTED 38/38); at `%1 k` on `%pick` NOTHING for `0` / `1` (track DF5: the false premise
`PickDrop` is gone, `dfGS_pickKeep`) and, for another constant, the bomb's `TailRun` (no such step in the corpus).  Scratch `track-o51/v/v4.lean`
(the registered compiles and the 396 witnesses). -/
structure LeafRun {Γ : Type} [GMark Γ] (nm : Nomm) (goal : CGoalL S) (R : List (Lazy S)) (γ : Γ) (Gs : List (GEl S Γ))
    (s : GenSf Map) : Prop where
  bomb : nm = Nomm.n0 0 → ∀ laz th, goal = CGoalL.next laz th → ∀ x q, TW (treeEs laz th.there) x q → x ≠ th.there →
    TW (elEs ((CGoalL.next (ofSure Sure.bunt) (jmp0 s.g.bo), R, γ) : GEl S Γ)) x q ∨
    (∀ e ∈ Gs, UnM e → ∀ t ∈ gTgts e.1, ¬ RFrom s.g.blocks t x) ∨
    OrphA ((CGoalL.next (ofSure Sure.bunt) (jmp0 s.g.bo), R, γ) :: Gs)
      { s.g with re := s.g.re, bo := s.g.bo + 1,
                 blocks := HoonMap.put s.g.blocks s.g.bo ⟨[], [], Termin.bom (some th.there)⟩ } s.soft q ∨
    DefAt s x q

/-- **`hleaf` of `kuStepsGS_of` at `DFG ∧ DFSide ∧ DFBare`** (track O51v): `dfGS_leafAxis`, `dfGS_leafBomb`,
`dfGS_leafImm`, `dfGS_leafPick` by the operator and the goal; ONE premise `hL`: `LeafRun` at the pre-state of every
leaf step.  Track DF3: `dfGS_leafAxis`'s premises from `DFBare` (`simpleRun_of`). -/
theorem dfGS_hleaf [MapKeys Map] {Γ : Type} [GMark Γ]
    (hL : ∀ (nm : Nomm) (goal : CGoalL S) (R : List (Lazy S)) (γ : Γ) (Gs : List (GEl S Γ)) (s : GenSf Map),
      GoalJ NoA goal → DFG ((goal, R, γ) :: Gs) s → DFSide ((goal, R, γ) :: Gs) s → LeafRun nm goal R γ Gs s) :
    ∀ (env : CallEnv) (sup : Option Nomm) (nm : Nomm) (goal : CGoalL S) (region : List Nat) (R : List (Lazy S))
      (γ : Γ) (Gs : List (GEl S Γ)), ((∃ ax, nm = Nomm.n0 ax) ∨ ∃ k, nm = Nomm.n1 k ∧ ∀ laz th, goal ≠ CGoalL.next laz th) →
      GoalJ NoA goal → ∀ (s : GenSf Map) x s', LG goal s.g → liftS (runLC env sup nm goal region) s = some (x, s') →
      DFG ((goal, R, γ) :: Gs) s ∧ DFSide ((goal, R, γ) :: Gs) s ∧ DFBare ((goal, R, γ) :: Gs) s →
      GXl s.g.re (sarG goal) →
      DFG ((x.goal, R, γ) :: Gs) s' ∧ DFSide ((x.goal, R, γ) :: Gs) s' := by
  intro env sup nm goal region R γ Gs hn hg s x s' _ e i _
  obtain ⟨D, St, B⟩ := i
  have L := hL nm goal R γ Gs s hg D St
  rcases hn with ⟨ax, rfl⟩ | ⟨k, rfl, hk⟩
  · by_cases hax : ax = 0
    · subst hax
      cases goal with
      | next laz th =>
        exact dfGS_leafBomb env sup _ region R γ Gs s (tailRun_bomb _ D B fun x q hq hx =>
          L.bomb rfl laz th rfl x q hq (fun h => hx (by rw [h]; exact List.mem_singleton_self _))) x s' e D St B
      | pick y n =>
        exact dfGS_leafBomb env sup _ region R γ Gs s (tailRun_bombNN _ D B fun _ _ h => by cases h) x s' e D St B
      | done =>
        exact dfGS_leafBomb env sup _ region R γ Gs s (tailRun_bombNN _ D B fun _ _ h => by cases h) x s' e D St B
    · obtain ⟨hR, hss⟩ := simpleRun_of D B
      exact dfGS_leafAxis env sup ax goal region R γ Gs hax hg s x s' e D St hR hss
  · cases goal with
    | next laz th => exact absurd rfl (hk laz th)
    | done => exact dfGS_leafImm env sup k region R γ Gs s x s' e D St B (tailRun_imm k D St B)
    | pick y n =>
      exact dfGS_leafPick env sup k y n region R γ Gs s x s' e D St B
        fun _ _ => tailRun_bombNN _ D B fun _ _ h => by cases h

#check @LeafRun
#check @dfGS_hleaf
#print axioms dfGS_hleaf

end Raw
end SkaModel
end Formalization
