import lemmas.RunS.RunHop

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]
variable {blQ : Type} {blT : Formalization.SkaModel.Frame → blQ} {blO : Formalization.SkaModel.Frame → Formalization.SkaModel.Frame} {blG : Formalization.SkaModel.Trace → Prop} [Formalization.SkaModel.RunSpec.BlurAt blT blO blG]

/-! # (EPI-DOM): the pure theory of the path frames

(Track RN1, thirty-fourth run, Fable 5.2, 2026-12-21.)

`S1Rest.before` says of the state that `+run` hands back: for every open deferred `%mean` at the block of the bond
`x` with the epilogue `ep`, `¬ Before s x ep then.nex` (every way from `then.nex` to the epilogue passes the block
of the bond).  This file is the part of its proof that reads no step of the compiler.  NO LAW CARRIES THESE
CLAUSES YET: the three of section 4 are what a call of `$` must hand back, and `epiFree_of` / `epiFree_top` are
how `before` follows from them.

1. `Edge s u t`: one step of `Before` (a jump of the terminator of the open code, or the `out` of an open call
   that is no tail call); `Before.step`, `Before.inv`, `Edge.lt`.
2. `PFr n s s'` (THE PATH FRAME): a way of `s'` between two blocks below `n` that passes no `o` is a way of `s`.
   `pfr_of_home`: from the edges, when every new block that an old block reaches has ONE old block as its home;
   `PFr.cut`: its instance at the hypotheses of `StOK_cut` (`+meet-lax` puts new blocks in front of what one
   block held); `pfr_of_old`, `PFr.of_lt`, `PFr.emit`: no old block changes.
3. `ThP n s s' T th` (THE WAYS FROM `then.nex`): a way of `s'` from `th` to a block below `n` goes on from a
   block of `T` (the targets of the goal) by a way of `s`.  `ThP.old`, `ThP.succ`, `ThP.comp`, `ThP.frame`,
   `ThP.emit`.
4. `EpiFree s u`: `u` is behind no epilogue.  `BornP n s' th`: of the calls at or above `n` (born since), `th`
   is behind no epilogue and no block below `n` is.  `RecFr n s s'`: a call open at a block below `n` was open
   there with the same kind and `aux`.  `epiFree_of`: (EPI-DOM) of `th` in `s'` from (EPI-DOM) of the targets of
   the goal in `s`; `epiFree_top`: with no block before, from `BornP 0` alone; `BornP.seq`: two calls of `$` in
   a row; `BornP.keep`, `BornP.emit`: the two branches of `%6` and the block that joins them.

5. `EJ n s s' T` (THE FRAME OF THE EDGES, the clause for the laws): `EJ.pfr`, `EJ.thP`, `EJ.refl`, `EJ.wide`,
   `EJ.emit`, `EJ.ofEdges`, `EJ.same`, `EJ.prepU`, `EJ.base`, `EJ.trans` (the twins of the lemmas of `Jmps`).

EXECUTED (harness H71 / H73, `S/relink/h71/`, at every sub-run): `sEpiFrOld`, `sEpiFrRec`, `sEpiFrBorn` (the
frames at the epilogues), `sEdgeOld`, `sEdgeOldS`, `sEdgeOldCut`, `sEdgeNewT` (the edges); `eEpiDom`,
`eEpiDomGoal` (the conclusion, H39 on). -/

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.Raw.SectCountCheck
open Formalization.Compiler (TreapMap)
open Lazy

/-! ## 1. Edges -/

/-- One step of `Before` and `Reach`: a jump of the terminator of the block `u` of the open code to `t`, or the
`out` of an open call at `u` that is no tail call. -/
def Edge (s : GenSf TM) (u t : Nat) : Prop :=
  (∃ b j, HoonMap.get (unpM s.g) u = some b ∧ j ∈ Opt.getJmps b.fin ∧ j.there = t) ∨
  (∃ c, HoonMap.get s.soft u = some c ∧ c.kin ≠ 1 ∧ c.out = t)

theorem Before.step {s : GenSf TM} {o t x y : Nat} (hx : x ≠ o) (he : Edge s x y) (h : Before s o t y) :
    Before s o t x := by
  rcases he with ⟨b, j, hb, hj, rfl⟩ | ⟨c, hc, hk, rfl⟩
  · exact Before.jmp hx hb hj h
  · exact Before.soft hx hc hk h

theorem Before.inv {s : GenSf TM} {o t x : Nat} (h : Before s o t x) :
    x = t ∨ (x ≠ o ∧ ∃ y, Edge s x y ∧ Before s o t y) := by
  cases h with
  | refl => exact Or.inl rfl
  | jmp hx hb hj h => exact Or.inr ⟨hx, _, Or.inl ⟨_, _, hb, hj, rfl⟩, h⟩
  | soft hx hc hk h => exact Or.inr ⟨hx, _, Or.inr ⟨_, hc, hk, rfl⟩, h⟩

theorem finTargets_jmps (f : Termin) : finTargets f = (Opt.getJmps f).map (·.there) := by
  cases f <;> rfl

/-- An edge of a well formed state is between two blocks below `bo-gen`. -/
theorem Edge.lt {s : GenSf TM} (hok : StOK s) {u t : Nat} (he : Edge s u t) : u < s.g.bo ∧ t < s.g.bo := by
  rcases he with ⟨b, j, hb, hj, rfl⟩ | ⟨c, hc, hk, rfl⟩
  · rw [get_unpM] at hb
    cases hg : HoonMap.get s.g.blocks u with
    | none => rw [hg] at hb; cases hb
    | some b0 =>
      rw [hg] at hb
      simp only [Option.map_some, Option.some.injEq] at hb
      have hl := hok.lab u b0 hg
      refine ⟨hl.1, hl.2 _ ?_⟩
      have hm : j.there ∈ finTargets b.fin := by
        rw [finTargets_jmps]; exact List.mem_map_of_mem hj
      rw [← hb] at hm
      simpa only [renBlob, finTargets_renFin] using hm
  · exact ⟨hok.key_lt hc, hok.soft.out u c hc hk⟩

/-- An edge read on `blocks.gen` (the jump targets do not depend on `cond.gen`). -/
theorem Edge.blk {s : GenSf TM} {u t : Nat} (he : Edge s u t) :
    (∃ b0, HoonMap.get s.g.blocks u = some b0 ∧ t ∈ finTargets b0.fin) ∨
      (∃ c, HoonMap.get s.soft u = some c ∧ c.kin ≠ 1 ∧ c.out = t) := by
  rcases he with ⟨b, j, hb, hj, rfl⟩ | h
  · rw [get_unpM] at hb
    cases hg : HoonMap.get s.g.blocks u with
    | none => rw [hg] at hb; cases hb
    | some b0 =>
      rw [hg] at hb
      simp only [Option.map_some, Option.some.injEq] at hb
      have hm : j.there ∈ finTargets b.fin := by
        rw [finTargets_jmps]; exact List.mem_map_of_mem hj
      rw [← hb] at hm
      exact Or.inl ⟨b0, rfl, by simpa only [renBlob, finTargets_renFin] using hm⟩
  · exact Or.inr h

theorem Edge.of_blk {s : GenSf TM} {u t : Nat} {b0 : Blob} (hb : HoonMap.get s.g.blocks u = some b0)
    (ht : t ∈ finTargets b0.fin) : Edge s u t := by
  have hm : t ∈ finTargets (renBlob (unproxy s.g.cond) b0).fin := by
    simpa only [renBlob, finTargets_renFin] using ht
  rw [finTargets_jmps] at hm
  obtain ⟨j, hj, e⟩ := List.mem_map.1 hm
  exact Or.inl ⟨_, j, by rw [get_unpM, hb]; rfl, hj, e⟩

/-- A way from a label that is no block ends there. -/
theorem Before.of_ge {s : GenSf TM} (hok : StOK s) {o t x : Nat} (hx : s.g.bo ≤ x) (h : Before s o t x) : x = t := by
  rcases h.inv with e | ⟨_, y, he, _⟩
  · exact e
  · have := (Edge.lt hok he).1
    omega

/-- The edges are between labels of the state (all that the frames of the edges read of a well formed state). -/
def ELt (s : GenSf TM) : Prop := ∀ u t, Edge s u t → u < s.g.bo ∧ t < s.g.bo

theorem StOK.elt {s : GenSf TM} (hok : StOK s) : ELt s := fun _ _ he => Edge.lt hok he

/-- The soft calls that go out are at labels of the state and go out to labels of the state. -/
def SoftLt (s : GenSf TM) : Prop :=
  ∀ u c, HoonMap.get s.soft u = some c → c.kin ≠ 1 → u < s.g.bo ∧ c.out < s.g.bo

theorem StOK.softLt {s : GenSf TM} (hok : StOK s) : SoftLt s :=
  fun u c hc hk => Edge.lt hok (Or.inr ⟨c, hc, hk, rfl⟩)

/-- No call is open at a label at or above `bo-gen` (what `StOK` gives, and what stays when `re-gen` is set
back). -/
def SoftTop (s : GenSf TM) : Prop := ∀ x, s.g.bo ≤ x → HoonMap.get s.soft x = none

theorem StOK.softTop {s : GenSf TM} (hok : StOK s) : SoftTop s := fun _ hx => hok.soft_none hx

theorem SoftTop.same {s s' : GenSf TM} (h : SoftTop s) (hso : s'.soft = s.soft) (hbo : s'.g.bo = s.g.bo) :
    SoftTop s' := fun x hx => by rw [hso]; exact h x (by rw [← hbo]; exact hx)

/-- The epilogue of an open deferred `%mean` is below `bo-gen` ((EPI-LT) of `StOK`). -/
def EpiLt (s : GenSf TM) : Prop :=
  ∀ o e, HoonMap.get s.soft o = some e → e.kin = 2 → ∀ ep body, e.aux = some (ep, body) → ep < s.g.bo

theorem StOK.epiLt {s : GenSf TM} (hok : StOK s) : EpiLt s := hok.soft.epi

/-- **What the clauses of (EPI-DOM) read of the state before a call**: the part of `StOK` that stays when
`re-gen` is set back (the base states of `RunCallN.lean` are no `StOK`). -/
structure Lite (s : GenSf TM) : Prop where
  elt : ELt s
  top : SoftTop s
  epi : EpiLt s

theorem StOK.lite {s : GenSf TM} (hok : StOK s) : Lite s := ⟨hok.elt, hok.softTop, hok.epiLt⟩

/-! ## 2. The path frame -/

/-- **THE PATH FRAME** below `n`: a way of `s'` from a block below `n` to a block below `n` that passes no `o`
is a way of `s`. -/
def PFr (n : Nat) (s s' : GenSf TM) : Prop := ∀ o t u, u < n → t < n → Before s' o t u → Before s o t u

theorem PFr.refl (n : Nat) (s : GenSf TM) : PFr n s s := fun _ _ _ _ _ h => h

theorem PFr.trans {n : Nat} {s s' s'' : GenSf TM} (h1 : PFr n s s') (h2 : PFr n s' s'') : PFr n s s'' :=
  fun o t u hu ht h => h1 o t u hu ht (h2 o t u hu ht h)

theorem PFr.mono {n n' : Nat} {s s' : GenSf TM} (h : PFr n s s') (hn : n' ≤ n) : PFr n' s s' :=
  fun o t u hu ht hb => h o t u (by omega) (by omega) hb

/-- **The path frame from the edges, with homes.**  An old block jumps where it jumped, or to a new block whose
home it is; a new block with a home jumps to new blocks of the same home, or where its home jumped.  (A new block
with no home is reached from no old block.)  This is the shape of `StOK_cut`: `+meet-lax` puts new blocks in front
of what ONE block held. -/
theorem pfr_of_home {n : Nat} {s s' : GenSf TM} (h : Nat → Option Nat)
    (hA : ∀ u t, u < n → Edge s' u t → (t < n ∧ Edge s u t) ∨ (n ≤ t ∧ h t = some u))
    (hB : ∀ u t c, n ≤ u → h u = some c → Edge s' u t → (n ≤ t ∧ h t = some c) ∨ (t < n ∧ Edge s c t)) :
    PFr n s s' := by
  intro o t u hu ht hb
  have stepK : ∀ x y, x ≠ o → Edge s' x y →
      ((y < n → Before s o t y) ∧ (n ≤ y → ∀ c, h y = some c → ∃ t1, Edge s c t1 ∧ Before s o t t1)) →
      ((x < n → Before s o t x) ∧ (n ≤ x → ∀ c, h x = some c → ∃ t1, Edge s c t1 ∧ Before s o t t1)) := by
    intro x y hx he ky
    constructor
    · intro hxn
      rcases hA x y hxn he with ⟨hy, he0⟩ | ⟨hy, hh⟩
      · exact Before.step hx he0 (ky.1 hy)
      · obtain ⟨t1, e1, b1⟩ := ky.2 hy x hh
        exact Before.step hx e1 b1
    · intro hxn c hc
      rcases hB x y c hxn hc he with ⟨hy, hh⟩ | ⟨hy, he0⟩
      · exact ky.2 hy c hh
      · exact ⟨y, he0, ky.1 hy⟩
  have key : ∀ x, Before s' o t x →
      ((x < n → Before s o t x) ∧ (n ≤ x → ∀ c, h x = some c → ∃ t1, Edge s c t1 ∧ Before s o t t1)) := by
    intro x hx
    induction hx with
    | refl => exact ⟨fun _ => Before.refl, fun hge => absurd ht (by omega)⟩
    | jmp hx hb hj _ ih => exact stepK _ _ hx (Or.inl ⟨_, _, hb, hj, rfl⟩) ih
    | soft hx hc hk _ ih => exact stepK _ _ hx (Or.inr ⟨_, hc, hk, rfl⟩) ih
  exact (key u hb).1 hu

/-- The path frame when every old block jumps where it jumped. -/
theorem pfr_of_old {n : Nat} {s s' : GenSf TM} (hA : ∀ u t, u < n → Edge s' u t → t < n ∧ Edge s u t) :
    PFr n s s' :=
  pfr_of_home (fun _ => none) (fun u t hu he => Or.inl (hA u t hu he)) (fun _ _ _ _ hc _ => by cases hc)

/-- The open code and the calls below the old `bo-gen` are the same: the path frame. -/
theorem PFr.of_lt {s s' : GenSf TM} (hok : StOK s)
    (hb : ∀ o, o < s.g.bo → HoonMap.get (unpM s'.g) o = HoonMap.get (unpM s.g) o)
    (hs : ∀ o, o < s.g.bo → HoonMap.get s'.soft o = HoonMap.get s.soft o) : PFr s.g.bo s s' :=
  pfr_of_old (fun u t hu he => by
    have he0 : Edge s u t := by
      rcases he with ⟨b, j, hb', hj, e⟩ | ⟨c, hc, hk, e⟩
      · exact Or.inl ⟨b, j, by rw [← hb u hu]; exact hb', hj, e⟩
      · exact Or.inr ⟨c, by rw [← hs u hu]; exact hc, hk, e⟩
    exact ⟨(Edge.lt hok he0).2, he0⟩)

/-- The path frame of an `+emit`. -/
theorem PFr.emit {s : GenSf TM} (hok : StOK s) (b : Blob) : PFr s.g.bo s (emitS s b) :=
  PFr.of_lt hok (fun o ho => by rw [get_unpM_emitS, if_neg (Nat.ne_of_lt ho)]) (fun _ _ => rfl)

/-- **The path frame of a cut** (the shape of `StOK_cut`, `RunMeetLax.lean`): one block `o` gets new blocks in
front of what it held.  `o` jumps to new blocks only; a new block jumps to new blocks or where `o` jumped; every
other old block is as it was; the calls are the same. -/
theorem PFr.cut {s s' : GenSf TM} (hok : StOK s) (o : Nat) (bo : Blob) (hbo : HoonMap.get s.g.blocks o = some bo)
    (hso : s'.soft = s.soft)
    (hb : ∀ x b, HoonMap.get s'.g.blocks x = some b →
      (x ≠ o ∧ HoonMap.get s.g.blocks x = some b) ∨
      ((x = o ∨ s.g.bo ≤ x) ∧ ∀ t ∈ finTargets b.fin, s.g.bo ≤ t ∨ (x ≠ o ∧ t ∈ finTargets bo.fin))) :
    PFr s.g.bo s s' := by
  refine pfr_of_home (fun t => if s.g.bo ≤ t then some o else none) (fun u t hu he => ?_) (fun u t c hu hc he => ?_)
  · rcases he.blk with ⟨b, hb', ht⟩ | ⟨c, hc, hk, e⟩
    · rcases hb u b hb' with ⟨_, h1⟩ | ⟨h1, h2⟩
      · have he0 : Edge s u t := Edge.of_blk h1 ht
        exact Or.inl ⟨(Edge.lt hok he0).2, he0⟩
      · have huo : u = o := h1.resolve_right (by omega)
        rcases h2 t ht with h3 | ⟨h3, _⟩
        · exact Or.inr ⟨h3, by rw [if_pos h3, huo]⟩
        · exact absurd huo h3
    · have he0 : Edge s u t := Or.inr ⟨c, by rw [← hso]; exact hc, hk, e⟩
      exact Or.inl ⟨(Edge.lt hok he0).2, he0⟩
  · rw [if_pos hu] at hc
    cases hc
    rcases he.blk with ⟨b, hb', ht⟩ | ⟨c', hc', _, _⟩
    · rcases hb u b hb' with ⟨_, h1⟩ | ⟨_, h2⟩
      · have := (hok.lab u b h1).1
        omega
      · rcases h2 t ht with h3 | ⟨_, h3⟩
        · exact Or.inl ⟨h3, by rw [if_pos h3]⟩
        · exact Or.inr ⟨(hok.lab o bo hbo).2 t h3, Edge.of_blk hbo h3⟩
    · rw [hso, hok.soft_none hu] at hc'
      cases hc'

/-! ## 3. The ways from `then.nex` -/

/-- **THE WAYS FROM `th`**: a way of `s'` from `th` to a block below `n` that passes no `o` goes on from a block
of `T` by a way of `s`. -/
def ThP (n : Nat) (s s' : GenSf TM) (T : Nat → Prop) (th : Nat) : Prop :=
  ∀ o t, t < n → Before s' o t th → ∃ g, T g ∧ Before s o t g

/-- `th` is a target of the goal. -/
theorem ThP.old {n : Nat} {s s' : GenSf TM} {T : Nat → Prop} {th : Nat} (h : PFr n s s') (hT : T th)
    (hth : th < n) : ThP n s s' T th :=
  fun o t ht hb => ⟨th, hT, h o t th hth ht hb⟩

/-- `th` is a new block: from its jumps. -/
theorem ThP.succ {n : Nat} {s s' : GenSf TM} {T : Nat → Prop} {th : Nat} (hth : n ≤ th)
    (h : ∀ y, Edge s' th y → ThP n s s' T y) : ThP n s s' T th := by
  intro o t ht hb
  rcases hb.inv with e | ⟨_, y, he, hy⟩
  · omega
  · exact h y he o t ht hy

theorem ThP.wide {n : Nat} {s s' : GenSf TM} {T T' : Nat → Prop} {th : Nat} (h : ThP n s s' T th)
    (hT : ∀ g, T g → T' g) : ThP n s s' T' th := fun o t ht hb => by
  obtain ⟨g, hg, hb'⟩ := h o t ht hb
  exact ⟨g, hT g hg, hb'⟩

/-- Two calls in a row: the second goes toward what the first handed back. -/
theorem ThP.comp {n n1 : Nat} {s s1 s' : GenSf TM} {T T1 : Nat → Prop} {th2 : Nat}
    (h2 : ThP n1 s1 s' T1 th2) (h1 : ∀ g, T1 g → ThP n s s1 T g) (hn : n ≤ n1) : ThP n s s' T th2 := by
  intro o t ht hb
  obtain ⟨g, hg, hbg⟩ := h2 o t (by omega) hb
  exact h1 g hg o t ht hbg

/-- A later step that keeps the ways between old blocks. -/
theorem ThP.frame {n n1 : Nat} {s s1 s' : GenSf TM} {T : Nat → Prop} {th : Nat} (h1 : ThP n s s1 T th)
    (h2 : PFr n1 s1 s') (hth : th < n1) (hn : n ≤ n1) : ThP n s s' T th :=
  fun o t ht hb => h1 o t ht (h2 o t th hth (by omega) hb)

/-- **The ways from a block just emitted** go on from its jump targets. -/
theorem ThP.emit {s : GenSf TM} (hok : StOK s) (b : Blob) (hb : ∀ t ∈ finTargets b.fin, t < s.g.bo) :
    ThP s.g.bo s (emitS s b) (fun g => g ∈ finTargets b.fin) s.g.bo :=
  ThP.succ (Nat.le_refl _) (fun y he => by
    have hy : y ∈ finTargets b.fin := by
      rcases he.blk with ⟨b0, hb0, ht⟩ | ⟨c, hc, _, _⟩
      · have hb0' : HoonMap.get (HoonMap.put s.g.blocks s.g.bo b) s.g.bo = some b0 := hb0
        rw [HoonMap.get_put, if_pos rfl] at hb0'
        cases hb0'
        exact ht
      · have hc' : HoonMap.get s.soft s.g.bo = some c := hc
        rw [hok.soft_none (Nat.le_refl _)] at hc'
        cases hc'
    exact ThP.old (PFr.emit hok b) hy (hb y hy))

/-! ## 4. (EPI-DOM) -/

/-- **(EPI-DOM) at `u`**: `u` is behind no epilogue: every way from `u` to the epilogue of an open deferred
`%mean` passes the block of its bond. -/
def EpiFree (s : GenSf TM) (u : Nat) : Prop :=
  ∀ x c ep body, HoonMap.get s.soft x = some c → c.kin = 2 → c.aux = some (ep, body) → ¬ Before s x ep u

/-- **The calls born at or above `n`**: `th` is behind no epilogue of theirs, and no block below `n` is. -/
def BornP (n : Nat) (s' : GenSf TM) (th : Nat) : Prop :=
  ∀ x c ep body, HoonMap.get s'.soft x = some c → c.kin = 2 → c.aux = some (ep, body) → n ≤ x →
    ¬ Before s' x ep th ∧ ∀ u, u < n → ¬ Before s' x ep u

/-- A call that is open at a block below `n` was open there, with the same kind and `aux`. -/
def RecFr (n : Nat) (s s' : GenSf TM) : Prop :=
  ∀ x c', x < n → HoonMap.get s'.soft x = some c' →
    ∃ c, HoonMap.get s.soft x = some c ∧ c'.kin = c.kin ∧ c'.aux = c.aux

/-- **(EPI-DOM) of what a call hands back**, from (EPI-DOM) of the targets of its goal. -/
theorem epiFree_of {s s' : GenSf TM} {T : Nat → Prop} {th : Nat} (hok : StOK s)
    (hR : RecFr s.g.bo s s') (hT : ThP s.g.bo s s' T th) (hB : BornP s.g.bo s' th)
    (hpre : ∀ g, T g → EpiFree s g) : EpiFree s' th := by
  intro x c ep body hc hk ha hb
  by_cases hx : x < s.g.bo
  · obtain ⟨c0, hc0, e1, e2⟩ := hR x c hx hc
    have hep : ep < s.g.bo := hok.soft.epi x c0 hc0 (e1 ▸ hk) ep body (e2 ▸ ha)
    obtain ⟨g, hg, hbg⟩ := hT x ep hep hb
    exact hpre g hg x c0 ep body hc0 (e1 ▸ hk) (e2 ▸ ha) hbg
  · exact (hB x c ep body hc hk ha (by omega)).1 hb

/-- With no block before the run: every call is born in it. -/
theorem epiFree_top {s' : GenSf TM} {th : Nat} (hB : BornP 0 s' th) : EpiFree s' th :=
  fun x c ep body hc hk ha => (hB x c ep body hc hk ha (Nat.zero_le _)).1

/-- **Two calls of `$` in a row**: the first from `n` hands back `th1` in `s1`; the second, from `s1`, goes toward
targets `T1`, each of which is `th1` or a block below `n`. -/
theorem BornP.seq {n : Nat} {s1 s' : GenSf TM} {T1 : Nat → Prop} {th1 th2 : Nat} (hok1 : EpiLt s1)
    (hn : n ≤ s1.g.bo) (h1 : BornP n s1 th1) (h2 : BornP s1.g.bo s' th2) (hR : RecFr s1.g.bo s1 s')
    (hP : PFr s1.g.bo s1 s') (hT : ThP s1.g.bo s1 s' T1 th2) (hT1 : ∀ g, T1 g → g = th1 ∨ g < n) :
    BornP n s' th2 := by
  intro x c ep body hc hk ha hx
  by_cases hx1 : x < s1.g.bo
  · obtain ⟨c0, hc0, e1, e2⟩ := hR x c hx1 hc
    have hep : ep < s1.g.bo := hok1 x c0 hc0 (e1 ▸ hk) ep body (e2 ▸ ha)
    obtain ⟨d1, d2⟩ := h1 x c0 ep body hc0 (e1 ▸ hk) (e2 ▸ ha) hx
    refine ⟨fun hb => ?_, fun u hu hb => d2 u hu (hP x ep u (by omega) hep hb)⟩
    obtain ⟨g, hg, hbg⟩ := hT x ep hep hb
    rcases hT1 g hg with rfl | hg'
    · exact d1 hbg
    · exact d2 g hg' hbg
  · obtain ⟨d1, d2⟩ := h2 x c ep body hc hk ha (by omega)
    exact ⟨d1, fun u hu => d2 u (by omega)⟩

/-- **What an earlier call handed back stays free behind a later call** (the two branches of `%6`: the first
`then.nex` behind the run of the second branch). -/
theorem BornP.keep {n : Nat} {s1 s' : GenSf TM} {th th2 : Nat} (hok1 : EpiLt s1) (hn : n ≤ s1.g.bo)
    (h1 : BornP n s1 th) (h2 : BornP s1.g.bo s' th2) (hR : RecFr s1.g.bo s1 s') (hP : PFr s1.g.bo s1 s')
    (hth : th < s1.g.bo) : BornP n s' th := by
  intro x c ep body hc hk ha hx
  by_cases hx1 : x < s1.g.bo
  · obtain ⟨c0, hc0, e1, e2⟩ := hR x c hx1 hc
    have hep : ep < s1.g.bo := hok1 x c0 hc0 (e1 ▸ hk) ep body (e2 ▸ ha)
    obtain ⟨d1, d2⟩ := h1 x c0 ep body hc0 (e1 ▸ hk) (e2 ▸ ha) hx
    exact ⟨fun hb => d1 (hP x ep th hth hep hb), fun u hu hb => d2 u hu (hP x ep u (by omega) hep hb)⟩
  · obtain ⟨_, d2⟩ := h2 x c ep body hc hk ha (by omega)
    exact ⟨d2 th hth, fun u hu => d2 u (by omega)⟩

/-- **A block just emitted** whose jump targets are free is free (`th0`: any block that is, for the old
blocks). -/
theorem BornP.emit {n : Nat} {s : GenSf TM} {th0 : Nat} (hok : StOK s) (h0 : BornP n s th0) (b : Blob)
    (hb : ∀ t ∈ finTargets b.fin, t < s.g.bo ∧ BornP n s t) : BornP n (emitS s b) s.g.bo := by
  have P := PFr.emit hok b
  intro x c ep body hc hk ha hx
  have hc' : HoonMap.get s.soft x = some c := hc
  have hep : ep < s.g.bo := hok.soft.epi x c hc' hk ep body ha
  refine ⟨fun hbf => ?_, fun u hu hbf =>
    (h0 x c ep body hc' hk ha hx).2 u hu (P x ep u (by have := hok.key_lt hc'; omega) hep hbf)⟩
  rcases hbf.inv with e | ⟨_, y, he, hy⟩
  · omega
  · have hyt : y ∈ finTargets b.fin := by
      rcases he.blk with ⟨b0, hb0, ht⟩ | ⟨c1, hc1, _, _⟩
      · have hb0' : HoonMap.get (HoonMap.put s.g.blocks s.g.bo b) s.g.bo = some b0 := hb0
        rw [HoonMap.get_put, if_pos rfl] at hb0'
        cases hb0'
        exact ht
      · have hc1' : HoonMap.get s.soft s.g.bo = some c1 := hc1
        rw [hok.soft_none (Nat.le_refl _)] at hc1'
        cases hc1'
    obtain ⟨hlt, hB⟩ := hb y hyt
    exact (hB x c ep body hc' hk ha hx).1 (P x ep y hlt hep hy)

/-- The calls below `n` are the same. -/
theorem RecFr.of_lt {n : Nat} {s s' : GenSf TM} (h : ∀ o, o < n → HoonMap.get s'.soft o = HoonMap.get s.soft o) :
    RecFr n s s' := fun x c' hx hc' => ⟨c', by rw [← h x hx]; exact hc', rfl, rfl⟩

theorem RecFr.trans {n n1 : Nat} {s s1 s' : GenSf TM} (h1 : RecFr n s s1) (h2 : RecFr n1 s1 s') (hn : n ≤ n1) :
    RecFr n s s' := fun x c' hx hc' => by
  obtain ⟨c1, hc1, e1, e2⟩ := h2 x c' (by omega) hc'
  obtain ⟨c0, hc0, d1, d2⟩ := h1 x c1 hx hc1
  exact ⟨c0, hc0, e1.trans d1, e2.trans d2⟩

/-- No call is born: nothing to show. -/
theorem BornP.none {n : Nat} {s' : GenSf TM} {th : Nat} (h : ∀ x, n ≤ x → HoonMap.get s'.soft x = none) :
    BornP n s' th := fun x c _ _ hc _ _ hx => by rw [h x hx] at hc; cases hc

/-! ## 5. The frame of the edges, with homes (the clause that the laws will carry)

`PFr` and `ThP` are what (EPI-DOM) reads, but neither is a frame that the steps prove alone: a way from a new
block may go on from where an old block jumped (the blocks that `+meet-lax` puts in front of what one block held).
`EJ n s s' T` is the frame of the EDGES that gives both: every new block has a home (an old block: it is one of
the blocks in front of what its home held) or none (a block of the code toward the goal).  It composes
(`EJ.trans`), and a block that nothing jumps to has no home, so the ways from it are those of `ThP` (`EJ.thP`). -/

/-- The frame of the edges with the homes `h`. -/
structure EJh (n : Nat) (s s' : GenSf TM) (T : Nat → Prop) (h : Nat → Option Nat) : Prop where
  /-- an old block jumps where it jumped, or to a new block whose home it is -/
  old : ∀ u t, u < n → Edge s' u t → (t < n ∧ Edge s u t) ∨ (n ≤ t ∧ h t = some u)
  /-- a new block with a home jumps to new blocks of the same home, or where its home jumped -/
  home : ∀ u t c, n ≤ u → h u = some c → Edge s' u t → (n ≤ t ∧ h t = some c) ∨ (t < n ∧ Edge s c t)
  /-- a new block with no home jumps to new blocks with no home, or to a target of the goal -/
  spine : ∀ u t, n ≤ u → h u = none → Edge s' u t → (n ≤ t ∧ h t = none) ∨ (t < n ∧ T t)
  /-- a home is an old block, and a block with a home is jumped to -/
  ent : ∀ u c, n ≤ u → h u = some c → c < n ∧ ∃ y, Edge s' y u
  /-- a block that was jumped to is jumped to -/
  keep : ∀ y t, Edge s y t → ∃ y', Edge s' y' t

/-- **THE FRAME OF THE EDGES** below `n`, toward the targets `T`. -/
def EJ (n : Nat) (s s' : GenSf TM) (T : Nat → Prop) : Prop := ∃ h, EJh n s s' T h

theorem EJ.pfr {n : Nat} {s s' : GenSf TM} {T : Nat → Prop} (h : EJ n s s' T) : PFr n s s' := by
  obtain ⟨f, H⟩ := h
  exact pfr_of_home f H.old H.home

/-- **The ways from a new block that nothing jumps to** go on from the targets of the goal. -/
theorem EJ.thP {n : Nat} {s s' : GenSf TM} {T : Nat → Prop} (h : EJ n s s' T) {u : Nat} (hu : n ≤ u)
    (hno : ∀ y, ¬ Edge s' y u) : ThP n s s' T u := by
  have P := h.pfr
  obtain ⟨f, H⟩ := h
  have hfu : f u = none := by
    cases hf : f u with
    | none => rfl
    | some c => exact absurd (H.ent u c hu hf).2 (fun ⟨y, hy⟩ => hno y hy)
  intro o t ht hb
  have key : ∀ x, Before s' o t x → n ≤ x → f x = none → ∃ g, T g ∧ Before s o t g := by
    intro x hx
    have stepK : ∀ x y, Edge s' x y → Before s' o t y →
        (n ≤ y → f y = none → ∃ g, T g ∧ Before s o t g) →
        n ≤ x → f x = none → ∃ g, T g ∧ Before s o t g := by
      intro x y he hy ih hxn hfx
      rcases H.spine x y hxn hfx he with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ih h1 h2
      · exact ⟨y, h2, P o t y h1 ht hy⟩
    induction hx with
    | refl => exact fun hge _ => absurd ht (by omega)
    | jmp _ hb hj hy ih => exact stepK _ _ (Or.inl ⟨_, _, hb, hj, rfl⟩) hy ih
    | soft _ hc hk hy ih => exact stepK _ _ (Or.inr ⟨_, hc, hk, rfl⟩) hy ih
  exact key u hb hu hfu

theorem EJ.refl {s : GenSf TM} (hok : ELt s) (T : Nat → Prop) : EJ s.g.bo s s T :=
  ⟨fun _ => none,
   ⟨fun u t _ he => Or.inl ⟨(hok _ _ he).2, he⟩, (fun _ _ _ _ hc _ => by cases hc),
    (fun u t hu _ he => by have := (hok _ _ he).1; omega), (fun _ _ _ hc => by cases hc),
    fun y t he => ⟨y, he⟩⟩⟩

theorem EJ.wide {n : Nat} {s s' : GenSf TM} {T T' : Nat → Prop} (h : EJ n s s' T) (hT : ∀ t, t < n → T t → T' t) :
    EJ n s s' T' := by
  obtain ⟨f, H⟩ := h
  exact ⟨f, ⟨H.old, H.home, fun u t hu hf he => (H.spine u t hu hf he).imp id (fun h => ⟨h.1, hT t h.1 h.2⟩),
    H.ent, H.keep⟩⟩

/-- The frame of the edges of an `+emit`: the new block jumps to new blocks or to targets of the goal. -/
theorem EJ.emit {s : GenSf TM} (hok : StOK s) {T : Nat → Prop} (b : Blob)
    (hb : ∀ t ∈ finTargets b.fin, s.g.bo ≤ t ∨ T t) : EJ s.g.bo s (emitS s b) T := by
  have hold : ∀ u t, u < s.g.bo → Edge (emitS s b) u t → Edge s u t := by
    intro u t hu he
    rcases he with ⟨b', j, hb', hj, e⟩ | ⟨c, hc, hk, e⟩
    · rw [get_unpM_emitS, if_neg (Nat.ne_of_lt hu)] at hb'
      exact Or.inl ⟨b', j, hb', hj, e⟩
    · exact Or.inr ⟨c, hc, hk, e⟩
  refine ⟨fun _ => none, ⟨fun u t hu he => ?_, (fun _ _ _ _ hc _ => by cases hc), fun u t hu _ he => ?_,
    (fun _ _ _ hc => by cases hc), fun y t he => ⟨y, ?_⟩⟩⟩
  · have he0 := hold u t hu he
    exact Or.inl ⟨(Edge.lt hok he0).2, he0⟩
  · rcases he.blk with ⟨b0, hb0, ht⟩ | ⟨c, hc, _, _⟩
    · have hb0' : HoonMap.get (HoonMap.put s.g.blocks s.g.bo b) u = some b0 := hb0
      rw [HoonMap.get_put] at hb0'
      split at hb0'
      · cases hb0'
        rcases hb t ht with h1 | h1
        · exact Or.inl ⟨h1, rfl⟩
        · rcases Nat.lt_or_ge t s.g.bo with h2 | h2
          · exact Or.inr ⟨h2, h1⟩
          · exact Or.inl ⟨h2, rfl⟩
      · have := (hok.lab u b0 hb0').1
        omega
    · have hc' : HoonMap.get s.soft u = some c := hc
      rw [hok.soft_none hu] at hc'
      cases hc'
  · have hy := (Edge.lt hok he).1
    rcases he with ⟨b', j, hb', hj, e⟩ | ⟨c, hc, hk, e⟩
    · exact Or.inl ⟨b', j, by rw [get_unpM_emitS, if_neg (Nat.ne_of_lt hy)]; exact hb', hj, e⟩
    · exact Or.inr ⟨c, hc, hk, e⟩

/-- The frame of the edges when the two states have the same edges. -/
theorem EJ.ofEdges {s s' : GenSf TM} (hok : ELt s) (T : Nat → Prop) (h1 : ∀ u t, Edge s' u t → Edge s u t)
    (h2 : ∀ u t, Edge s u t → Edge s' u t) : EJ s.g.bo s s' T :=
  ⟨fun _ => none,
   ⟨fun u t _ he => Or.inl ⟨(hok _ _ (h1 u t he)).2, h1 u t he⟩, (fun _ _ _ _ hc _ => by cases hc),
    (fun u t hu _ he => by have := (hok _ _ (h1 u t he)).1; omega), (fun _ _ _ hc => by cases hc),
    fun y t he => ⟨y, h2 y t he⟩⟩⟩

/-- The same blocks and the same calls: the same edges (the jump targets do not read `cond.gen`). -/
theorem Edge.same {s s' : GenSf TM} (hg : s'.g.blocks = s.g.blocks) (hso : s'.soft = s.soft) {u t : Nat}
    (he : Edge s' u t) : Edge s u t := by
  rcases he.blk with ⟨b0, hb0, ht⟩ | ⟨c, hc, hk, e⟩
  · exact Edge.of_blk (by rw [← hg]; exact hb0) ht
  · exact Or.inr ⟨c, by rw [← hso]; exact hc, hk, e⟩

theorem EJ.same {s s' : GenSf TM} (hok : ELt s) (T : Nat → Prop) (hg : s'.g.blocks = s.g.blocks)
    (hso : s'.soft = s.soft) : EJ s.g.bo s s' T :=
  EJ.ofEdges hok T (fun _ _ he => he.same hg hso) (fun _ _ he => he.same hg.symm hso.symm)

/-- The raw blocks keep their terminators and the calls are the same: the same edges. -/
theorem Edge.sameFin {s s' : GenSf TM} (hso : s'.soft = s.soft)
    (hb : ∀ o, (HoonMap.get s'.g.blocks o).map (·.fin) = (HoonMap.get s.g.blocks o).map (·.fin)) {u t : Nat}
    (he : Edge s' u t) : Edge s u t := by
  rcases he.blk with ⟨b0, hb0, ht⟩ | ⟨c, hc, hk, e⟩
  · have h := hb u
    rw [hb0] at h
    cases hg : HoonMap.get s.g.blocks u with
    | none => rw [hg] at h; cases h
    | some b1 =>
      rw [hg] at h
      simp only [Option.map_some, Option.some.injEq] at h
      exact Edge.of_blk hg (by rw [← h]; exact ht)
  · exact Or.inr ⟨c, by rw [← hso]; exact hc, hk, e⟩

theorem EJ.sameFin {s s' : GenSf TM} (hok : ELt s) (T : Nat → Prop) (hso : s'.soft = s.soft)
    (hb : ∀ o, (HoonMap.get s'.g.blocks o).map (·.fin) = (HoonMap.get s.g.blocks o).map (·.fin)) :
    EJ s.g.bo s s' T :=
  EJ.ofEdges hok T (fun _ _ he => he.sameFin hso hb) (fun _ _ he => he.sameFin hso.symm (fun o => (hb o).symm))

open Classical in
/-- **The frame of the edges of a cut** (`+meet-lax`): the block `o` now jumps to new blocks; a new block jumps to
new blocks or where `o` jumped; every new block is jumped to; one block has the terminator that `o` had.  The
home of every new block is `o`. -/
theorem EJ.cut {s s' : GenSf TM} (hok : ELt s) (o : Nat) (bo : Blob) (hbo : HoonMap.get s.g.blocks o = some bo)
    (ho : o < s.g.bo) (hso : s'.soft = s.soft)
    (hb : ∀ x b, HoonMap.get s'.g.blocks x = some b →
      (x ≠ o ∧ HoonMap.get s.g.blocks x = some b) ∨
      ((x = o ∨ s.g.bo ≤ x) ∧ ∀ t ∈ finTargets b.fin, s.g.bo ≤ t ∨ (x ≠ o ∧ t ∈ finTargets bo.fin)))
    (hkeep : ∀ x b, x ≠ o → HoonMap.get s.g.blocks x = some b → HoonMap.get s'.g.blocks x = some b)
    (hent : ∀ x b, s.g.bo ≤ x → HoonMap.get s'.g.blocks x = some b → ∃ y, Edge s' y x)
    (hfin : ∃ x b, HoonMap.get s'.g.blocks x = some b ∧ b.fin = bo.fin) (T : Nat → Prop) : EJ s.g.bo s s' T := by
  have hsoft : ∀ {u t : Nat} {c : SoftCall}, HoonMap.get s'.soft u = some c → c.kin ≠ 1 → c.out = t → Edge s u t :=
    fun hc hk e => Or.inr ⟨_, by rw [← hso]; exact hc, hk, e⟩
  obtain ⟨h, hdef⟩ : ∃ h : Nat → Option Nat,
      ∀ t, h t = if s.g.bo ≤ t ∧ ∃ y, Edge s' y t then some o else none := ⟨_, fun _ => rfl⟩
  have H1 : ∀ t, s.g.bo ≤ t → (∃ y, Edge s' y t) → h t = some o := fun t h1 h2 => by rw [hdef, if_pos ⟨h1, h2⟩]
  have H2 : ∀ t c, h t = some c → c = o ∧ ∃ y, Edge s' y t := fun t c hc => by
    rw [hdef] at hc
    split at hc
    · next hh => exact ⟨(Option.some.inj hc).symm, hh.2⟩
    · cases hc
  refine ⟨h, ⟨?_, ?_, ?_, ?_, ?_⟩⟩
  · intro u t hu he
    rcases he.blk with ⟨b, hb', ht⟩ | ⟨c, hc, hk, e⟩
    · rcases hb u b hb' with ⟨_, h1⟩ | ⟨h1, h2⟩
      · have he0 : Edge s u t := Edge.of_blk h1 ht
        exact Or.inl ⟨(hok _ _ he0).2, he0⟩
      · have huo : u = o := h1.resolve_right (by omega)
        rcases h2 t ht with h3 | ⟨h3, _⟩
        · exact Or.inr ⟨h3, by rw [H1 t h3 ⟨u, he⟩, huo]⟩
        · exact absurd huo h3
    · have he0 := hsoft hc hk e
      exact Or.inl ⟨(hok _ _ he0).2, he0⟩
  · intro u t c hu hc he
    have hco := (H2 u c hc).1
    rcases he.blk with ⟨b, hb', ht⟩ | ⟨c', hc', hk, e⟩
    · rcases hb u b hb' with ⟨_, h1⟩ | ⟨_, h2⟩
      · have := (hok _ _ (Edge.of_blk h1 ht)).1; omega
      · rcases h2 t ht with h3 | ⟨_, h3⟩
        · exact Or.inl ⟨h3, by rw [H1 t h3 ⟨u, he⟩, hco]⟩
        · have he0 : Edge s o t := Edge.of_blk hbo h3
          exact Or.inr ⟨(hok _ _ he0).2, by rw [hco]; exact he0⟩
    · have := (hok _ _ (hsoft hc' hk e)).1; omega
  · intro u t hu hn he
    exfalso
    rcases he.blk with ⟨b, hb', _⟩ | ⟨c', hc', hk, e⟩
    · rw [H1 u hu (hent u b hu hb')] at hn; cases hn
    · have := (hok _ _ (hsoft hc' hk e)).1; omega
  · intro u c _ hc
    obtain ⟨e, h2⟩ := H2 u c hc
    exact ⟨by rw [e]; exact ho, h2⟩
  · intro y t he
    rcases he.blk with ⟨b0, hb0, ht⟩ | ⟨c, hc, hk, e⟩
    · by_cases hy : y = o
      · rw [hy, hbo] at hb0
        cases hb0
        obtain ⟨x, b, hx, hf⟩ := hfin
        exact ⟨x, Edge.of_blk hx (by rw [hf]; exact ht)⟩
      · exact ⟨y, Edge.of_blk (hkeep y b0 hy hb0) ht⟩
    · exact ⟨y, Or.inr ⟨c, by rw [hso]; exact hc, hk, e⟩⟩

/-- The raw blocks keep their terminators and every call keeps its kind and its `out` (a walk that puts ops in
front of blocks and requests into records): the same edges. -/
theorem Edge.finS {s s' : GenSf TM}
    (hb : ∀ o, (HoonMap.get s'.g.blocks o).map (·.fin) = (HoonMap.get s.g.blocks o).map (·.fin))
    (hs : ∀ o, (HoonMap.get s'.soft o).map (fun c => (c.kin, c.out)) =
      (HoonMap.get s.soft o).map (fun c => (c.kin, c.out))) {u t : Nat}
    (he : Edge s' u t) : Edge s u t := by
  rcases he.blk with ⟨b0, hb0, ht⟩ | ⟨c', hc', hk, e⟩
  · have h := hb u
    rw [hb0] at h
    cases hg : HoonMap.get s.g.blocks u with
    | none => rw [hg] at h; cases h
    | some b1 =>
      rw [hg] at h
      simp only [Option.map_some, Option.some.injEq] at h
      exact Edge.of_blk hg (by rw [← h]; exact ht)
  · have h := hs u
    rw [hc'] at h
    cases hg : HoonMap.get s.soft u with
    | none => rw [hg] at h; cases h
    | some c =>
      rw [hg] at h
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      exact Or.inr ⟨c, hg, by rw [← h.1]; exact hk, by rw [← h.2]; exact e⟩

theorem EJ.finS {s s' : GenSf TM} (hok : ELt s) (T : Nat → Prop)
    (hb : ∀ o, (HoonMap.get s'.g.blocks o).map (·.fin) = (HoonMap.get s.g.blocks o).map (·.fin))
    (hs : ∀ o, (HoonMap.get s'.soft o).map (fun c => (c.kin, c.out)) =
      (HoonMap.get s.soft o).map (fun c => (c.kin, c.out))) : EJ s.g.bo s s' T :=
  EJ.ofEdges hok T (fun _ _ he => he.finS hb hs)
    (fun _ _ he => he.finS (fun o => (hb o).symm) (fun o => (hs o).symm))

/-- **New blocks of the spine**: the old raw blocks and the calls are as they were, and a new block jumps to
new blocks or to targets. -/
theorem EJ.news {s s' : GenSf TM} (hok : ELt s) {T : Nat → Prop} (hso : s'.soft = s.soft)
    (hold : ∀ o, o < s.g.bo → HoonMap.get s'.g.blocks o = HoonMap.get s.g.blocks o)
    (hnew : ∀ o b, s.g.bo ≤ o → HoonMap.get s'.g.blocks o = some b →
      ∀ t ∈ finTargets b.fin, s.g.bo ≤ t ∨ T t) : EJ s.g.bo s s' T := by
  have hsoft : ∀ {u t : Nat} {c : SoftCall}, HoonMap.get s'.soft u = some c → c.kin ≠ 1 → c.out = t → Edge s u t :=
    fun hc hk e => Or.inr ⟨_, by rw [← hso]; exact hc, hk, e⟩
  refine ⟨fun _ => none, ⟨fun u t hu he => ?_, (fun _ _ _ _ hc _ => by cases hc), fun u t hu _ he => ?_,
    (fun _ _ _ hc => by cases hc), fun y t he => ⟨y, ?_⟩⟩⟩
  · rcases he.blk with ⟨b, hb, ht⟩ | ⟨c, hc, hk, e⟩
    · have he0 : Edge s u t := Edge.of_blk (by rw [← hold u hu]; exact hb) ht
      exact Or.inl ⟨(hok _ _ he0).2, he0⟩
    · have he0 := hsoft hc hk e
      exact Or.inl ⟨(hok _ _ he0).2, he0⟩
  · rcases he.blk with ⟨b, hb, ht⟩ | ⟨c, hc, hk, e⟩
    · rcases hnew u b hu hb t ht with h1 | h1
      · exact Or.inl ⟨h1, rfl⟩
      · rcases Nat.lt_or_ge t s.g.bo with h2 | h2
        · exact Or.inr ⟨h2, h1⟩
        · exact Or.inl ⟨h2, rfl⟩
    · have := (hok _ _ (hsoft hc hk e)).1; omega
  · rcases he.blk with ⟨b, hb, ht⟩ | ⟨c, hc, hk, e⟩
    · exact Edge.of_blk (by rw [hold y (hok _ _ he).1]; exact hb) ht
    · exact Or.inr ⟨c, by rw [hso]; exact hc, hk, e⟩

/-- Ops put in front of the blocks: the same edges (the twin of `Jmps.prepU`). -/
theorem EJ.prepU {s s' : GenSf TM} (hok : ELt s) (T : Nat → Prop) (hso : s'.soft = s.soft) (K : Nat → List Pole)
    (hb : ∀ o, HoonMap.get (unpM s'.g) o =
      (HoonMap.get (unpM s.g) o).map fun b => ⟨b.par, K o ++ b.body, b.fin⟩) : EJ s.g.bo s s' T :=
  EJ.ofEdges hok T
    (fun u t he => by
      rcases he with ⟨b', j, hb', hj, e⟩ | ⟨c, hc, hk, e⟩
      · rw [hb u] at hb'
        cases hg : HoonMap.get (unpM s.g) u with
        | none => rw [hg] at hb'; cases hb'
        | some b =>
          rw [hg] at hb'
          simp only [Option.map_some, Option.some.injEq] at hb'
          exact Or.inl ⟨b, j, hg, by rw [← hb'] at hj; exact hj, e⟩
      · exact Or.inr ⟨c, by rw [← hso]; exact hc, hk, e⟩)
    (fun u t he => by
      rcases he with ⟨b, j, hb', hj, e⟩ | ⟨c, hc, hk, e⟩
      · exact Or.inl ⟨⟨b.par, K u ++ b.body, b.fin⟩, j, by rw [hb u, hb']; rfl, hj, e⟩
      · exact Or.inr ⟨c, by rw [hso]; exact hc, hk, e⟩)

/-- Every block has ops in front, no block is new, and every call keeps its kind and its `out`: the same edges
(the twin of `NoJmp.keepU`, with the calls of a gate at soft labels). -/
theorem EJ.keepS {s s' : GenSf TM} (hok : ELt s) (T : Nat → Prop)
    (keep : ∀ x b, HoonMap.get (unpM s.g) x = some b →
      ∃ K, HoonMap.get (unpM s'.g) x = some ⟨b.par, K ++ b.body, b.fin⟩)
    (absent : ∀ x, HoonMap.get (unpM s.g) x = none → HoonMap.get (unpM s'.g) x = none)
    (hold : ∀ x c', HoonMap.get s'.soft x = some c' →
      ∃ c, HoonMap.get s.soft x = some c ∧ c'.kin = c.kin ∧ c'.out = c.out)
    (hsome : ∀ x c, HoonMap.get s.soft x = some c → (HoonMap.get s'.soft x).isSome = true) : EJ s.g.bo s s' T :=
  EJ.ofEdges hok T
    (fun u t he => by
      rcases he with ⟨b', j, hb', hj, e⟩ | ⟨c', hc', hk, e⟩
      · cases hg : HoonMap.get (unpM s.g) u with
        | none => rw [absent u hg] at hb'; cases hb'
        | some b =>
          obtain ⟨K, hK⟩ := keep u b hg
          rw [hK] at hb'
          cases hb'
          exact Or.inl ⟨b, j, hg, hj, e⟩
      · obtain ⟨c, hc, e1, e2⟩ := hold u c' hc'
        exact Or.inr ⟨c, hc, by rw [← e1]; exact hk, by rw [← e2]; exact e⟩)
    (fun u t he => by
      rcases he with ⟨b, j, hb', hj, e⟩ | ⟨c, hc, hk, e⟩
      · obtain ⟨K, hK⟩ := keep u b hb'
        exact Or.inl ⟨_, j, hK, hj, e⟩
      · cases hc' : HoonMap.get s'.soft u with
        | none => have := hsome u c hc; rw [hc'] at this; cases this
        | some c' =>
          obtain ⟨c0, hc0, e1, e2⟩ := hold u c' hc'
          rw [hc] at hc0
          cases hc0
          exact Or.inr ⟨c', hc', by rw [e1]; exact hk, by rw [e2]; exact e⟩)

/-- The same with the calls kept (the twin of `NoJmp.keepU`). -/
theorem EJ.keepU {s s' : GenSf TM} (hok : ELt s) (T : Nat → Prop) (hso : s'.soft = s.soft)
    (keep : ∀ x b, HoonMap.get (unpM s.g) x = some b →
      ∃ K, HoonMap.get (unpM s'.g) x = some ⟨b.par, K ++ b.body, b.fin⟩)
    (absent : ∀ x, HoonMap.get (unpM s.g) x = none → HoonMap.get (unpM s'.g) x = none) : EJ s.g.bo s s' T :=
  EJ.keepS hok T keep absent (fun x c' hc' => ⟨c', by rw [← hso]; exact hc', rfl, rfl⟩)
    (fun x c hc => by rw [hso, hc]; rfl)

/-- From an earlier base state with the same blocks and calls (the twin of `Jmps.base`). -/
theorem EJ.base {n : Nat} {sa sa' sb : GenSf TM} {T : Nat → Prop} (h : EJ n sa' sb T)
    (hg : sa'.g.blocks = sa.g.blocks) (hs : sa'.soft = sa.soft) : EJ n sa sb T := by
  obtain ⟨f, H⟩ := h
  exact ⟨f, ⟨fun u t hu he => (H.old u t hu he).imp (fun h => ⟨h.1, h.2.same hg hs⟩) id,
    fun u t c hu hc he => (H.home u t c hu hc he).imp id (fun h => ⟨h.1, h.2.same hg hs⟩),
    H.spine, H.ent, fun y t he => H.keep y t (he.same hg.symm hs.symm)⟩⟩

/-- To a later state with the same blocks and calls. -/
theorem EJ.tail {n : Nat} {sa sb sb' : GenSf TM} {T : Nat → Prop} (h : EJ n sa sb T)
    (hg : sb'.g.blocks = sb.g.blocks) (hs : sb'.soft = sb.soft) : EJ n sa sb' T := by
  obtain ⟨f, H⟩ := h
  exact ⟨f, ⟨fun u t hu he => H.old u t hu (he.same hg hs), fun u t c hu hc he => H.home u t c hu hc (he.same hg hs),
    fun u t hu hf he => H.spine u t hu hf (he.same hg hs),
    fun u c hu hc => ⟨(H.ent u c hu hc).1, (H.ent u c hu hc).2.elim fun y hy => ⟨y, hy.same hg.symm hs.symm⟩⟩,
    fun y t he => (H.keep y t he).elim fun y' hy' => ⟨y', hy'.same hg.symm hs.symm⟩⟩⟩

/-- **Two steps in a row.**  A target of the second step is a target of the first, or a new block of the first
that nothing jumps to (what the first call handed back). -/
theorem EJ.trans {n n1 : Nat} {s s1 s' : GenSf TM} {T T' : Nat → Prop} (h1 : EJ n s s1 T) (h2 : EJ n1 s1 s' T')
    (hn : n ≤ n1) (hT : ∀ t, T' t → (t < n ∧ T t) ∨ (n ≤ t ∧ ∀ y, ¬ Edge s1 y t)) : EJ n s s' T := by
  obtain ⟨f1, H1⟩ := h1
  obtain ⟨f2, H2⟩ := h2
  obtain ⟨h, hdef⟩ : ∃ h : Nat → Option Nat, ∀ u, h u = if u < n1 then f1 u else
      (match f2 u with
        | none => none
        | some c => if c < n then some c else f1 c) := ⟨_, fun _ => rfl⟩
  have F1 : ∀ t, t < n1 → h t = f1 t := fun t ht => by rw [hdef, if_pos ht]
  have F2 : ∀ t c, n1 ≤ t → f2 t = some c → c < n → h t = some c := fun t c ht hf hc => by
    rw [hdef, if_neg (by omega), hf]; exact if_pos hc
  have F3 : ∀ t c, n1 ≤ t → f2 t = some c → n ≤ c → h t = f1 c := fun t c ht hf hc => by
    rw [hdef, if_neg (by omega), hf]; exact if_neg (by omega)
  have F4 : ∀ t, n1 ≤ t → f2 t = none → h t = none := fun t ht hf => by
    rw [hdef, if_neg (by omega), hf]
  refine ⟨h, ⟨fun u t hu he => ?_, fun u t c hu hc he => ?_, fun u t hu hc he => ?_, fun u c hu hc => ?_,
    fun y t he => ?_⟩⟩
  · rcases H2.old u t (by omega) he with ⟨ht, he1⟩ | ⟨ht, hf⟩
    · rcases H1.old u t hu he1 with h3 | ⟨h3, h4⟩
      · exact Or.inl h3
      · exact Or.inr ⟨h3, by rw [F1 t ht]; exact h4⟩
    · exact Or.inr ⟨by omega, F2 t u ht hf hu⟩
  · rcases Nat.lt_or_ge u n1 with hu1 | hu1
    · rw [F1 u hu1] at hc
      rcases H2.old u t hu1 he with ⟨ht, he1⟩ | ⟨ht, hf⟩
      · rcases H1.home u t c hu hc he1 with ⟨h3, h4⟩ | h3
        · exact Or.inl ⟨h3, by rw [F1 t ht]; exact h4⟩
        · exact Or.inr h3
      · exact Or.inl ⟨by omega, by rw [F3 t u ht hf hu]; exact hc⟩
    · cases hf2 : f2 u with
      | none => rw [F4 u hu1 hf2] at hc; cases hc
      | some c2 =>
        rcases Nat.lt_or_ge c2 n with hc2 | hc2
        · rw [F2 u c2 hu1 hf2 hc2] at hc
          have hcc : c2 = c := Option.some.inj hc
          subst hcc
          rcases H2.home u t c2 hu1 hf2 he with ⟨ht, hf⟩ | ⟨ht, he1⟩
          · exact Or.inl ⟨by omega, F2 t c2 ht hf hc2⟩
          · rcases H1.old c2 t hc2 he1 with h3 | ⟨h3, h4⟩
            · exact Or.inr h3
            · exact Or.inl ⟨h3, by rw [F1 t ht]; exact h4⟩
        · rw [F3 u c2 hu1 hf2 hc2] at hc
          rcases H2.home u t c2 hu1 hf2 he with ⟨ht, hf⟩ | ⟨ht, he1⟩
          · exact Or.inl ⟨by omega, by rw [F3 t c2 ht hf hc2]; exact hc⟩
          · rcases H1.home c2 t c hc2 hc he1 with ⟨h3, h4⟩ | h3
            · exact Or.inl ⟨h3, by rw [F1 t ht]; exact h4⟩
            · exact Or.inr h3
  · rcases Nat.lt_or_ge u n1 with hu1 | hu1
    · rw [F1 u hu1] at hc
      rcases H2.old u t hu1 he with ⟨ht, he1⟩ | ⟨ht, hf⟩
      · rcases H1.spine u t hu hc he1 with ⟨h3, h4⟩ | h3
        · exact Or.inl ⟨h3, by rw [F1 t ht]; exact h4⟩
        · exact Or.inr h3
      · exact Or.inl ⟨by omega, by rw [F3 t u ht hf hu]; exact hc⟩
    · cases hf2 : f2 u with
      | none =>
        rcases H2.spine u t hu1 hf2 he with ⟨ht, hf⟩ | ⟨ht, hTt⟩
        · exact Or.inl ⟨by omega, F4 t ht hf⟩
        · rcases hT t hTt with h3 | ⟨h3, h4⟩
          · exact Or.inr h3
          · refine Or.inl ⟨h3, ?_⟩
            rw [F1 t ht]
            cases hf1 : f1 t with
            | none => rfl
            | some c' => exact absurd (H1.ent t c' h3 hf1).2 (fun ⟨y, hy⟩ => h4 y hy)
      | some c2 =>
        rcases Nat.lt_or_ge c2 n with hc2 | hc2
        · rw [F2 u c2 hu1 hf2 hc2] at hc; cases hc
        · rw [F3 u c2 hu1 hf2 hc2] at hc
          rcases H2.home u t c2 hu1 hf2 he with ⟨ht, hf⟩ | ⟨ht, he1⟩
          · exact Or.inl ⟨by omega, by rw [F3 t c2 ht hf hc2]; exact hc⟩
          · rcases H1.spine c2 t hc2 hc he1 with ⟨h3, h4⟩ | h3
            · exact Or.inl ⟨h3, by rw [F1 t ht]; exact h4⟩
            · exact Or.inr h3
  · rcases Nat.lt_or_ge u n1 with hu1 | hu1
    · rw [F1 u hu1] at hc
      obtain ⟨h3, y, hy⟩ := H1.ent u c hu hc
      exact ⟨h3, H2.keep y u hy⟩
    · cases hf2 : f2 u with
      | none => rw [F4 u hu1 hf2] at hc; cases hc
      | some c2 =>
        obtain ⟨_, hy⟩ := H2.ent u c2 hu1 hf2
        rcases Nat.lt_or_ge c2 n with hc2 | hc2
        · rw [F2 u c2 hu1 hf2 hc2] at hc
          cases hc
          exact ⟨hc2, hy⟩
        · rw [F3 u c2 hu1 hf2 hc2] at hc
          exact ⟨(H1.ent c2 c hc2 hc).1, hy⟩
  · obtain ⟨y1, hy1⟩ := H1.keep y t he
    exact H2.keep y1 t hy1

/-- **A hop block, then steps that keep the terminator of every block and lose no block** (`+split`, `+into`:
the twin of `split_jmps` and `into_jmps`; `fk` is `FinKeep`, `keep` and `hnew` are conjuncts of `split_runS` and
`into_runS`). -/
theorem EJ.hopFin {s s' : GenSf TM} (hok : StOK s) (th : Jmp) (hth : th.there < s.g.bo)
    (fk : ∀ o b', HoonMap.get s'.g.blocks o = some b' →
      ∃ b, HoonMap.get (emitS s ⟨[], [], Termin.hop th⟩).g.blocks o = some b ∧ b'.fin = b.fin)
    (hso : s'.soft = s.soft)
    (keep : ∀ x b, HoonMap.get (unpM s.g) x = some b →
      ∃ b', HoonMap.get (unpM s'.g) x = some b' ∧ b'.par = b.par)
    (hnew : ∃ b, HoonMap.get (unpM s'.g) s.g.bo = some b ∧ b.par = []) :
    EJ s.g.bo s s' (fun t => t = th.there) := by
  have e1 := EJ.emit hok (T := fun t => t = th.there) ⟨[], [], Termin.hop th⟩
    (fun t ht => by simp [finTargets] at ht; exact Or.inr ht)
  have hl : ELt (emitS s ⟨[], [], Termin.hop th⟩) := by
    intro u t he
    show u < s.g.bo + 1 ∧ t < s.g.bo + 1
    rcases he.blk with ⟨b0, hb0, ht⟩ | ⟨c, hc, hk, e⟩
    · have hb0' : HoonMap.get (HoonMap.put s.g.blocks s.g.bo ⟨[], [], Termin.hop th⟩) u = some b0 := hb0
      rw [HoonMap.get_put] at hb0'
      split at hb0'
      · next hu =>
        cases hb0'
        simp [finTargets] at ht
        omega
      · have := hok.elt u t (Edge.of_blk hb0' ht); omega
    · have := hok.elt u t (Or.inr ⟨c, hc, hk, e⟩); omega
  have hU : ∀ (g : Gen TM) (o : Nat) (b : Blob), HoonMap.get (unpM g) o = some b →
      (HoonMap.get g.blocks o).isSome = true := fun g o b hb => by
    rw [get_unpM] at hb
    cases hg : HoonMap.get g.blocks o with
    | none => rw [hg] at hb; cases hb
    | some _ => rfl
  have hdom : ∀ o b, HoonMap.get (emitS s ⟨[], [], Termin.hop th⟩).g.blocks o = some b →
      (HoonMap.get s'.g.blocks o).isSome = true := by
    intro o b hb
    have hb' : HoonMap.get (HoonMap.put s.g.blocks s.g.bo ⟨[], [], Termin.hop th⟩) o = some b := hb
    rw [HoonMap.get_put] at hb'
    split at hb'
    · next ho =>
      obtain ⟨b1, hb1, _⟩ := hnew
      rw [ho]; exact hU _ _ _ hb1
    · obtain ⟨b1, hb1, _⟩ := keep o (renBlob (unproxy s.g.cond) b) (by rw [get_unpM, hb']; rfl)
      exact hU _ _ _ hb1
  have e2 : EJ (s.g.bo + 1) (emitS s ⟨[], [], Termin.hop th⟩) s' (fun _ => False) :=
    EJ.sameFin hl _ hso (fun o => by
      cases h' : HoonMap.get s'.g.blocks o with
      | none =>
        cases h0 : HoonMap.get (emitS s ⟨[], [], Termin.hop th⟩).g.blocks o with
        | none => rfl
        | some b => have := hdom o b h0; rw [h'] at this; cases this
      | some b' =>
        obtain ⟨b, hb, e⟩ := fk o b' h'
        rw [hb]; simp [e])
  exact e1.trans e2 (Nat.le_succ _) (fun _ hf => hf.elim)

/-- `NoJmp` in terms of the edges: nothing jumps to the block. -/
theorem NoJmp.noEdge {s : GenSf TM} {t : Nat} (h : NoJmp s t) : ∀ y, ¬ Edge s y t := fun y he => by
  rcases he.blk with ⟨b0, hb0, ht⟩ | ⟨c, hc, hk, e⟩
  · exact h.blk y b0 hb0 ht
  · exact h.out y c hc hk e

/-! ## 6. The clauses at the sites of the laws -/

/-- The edges of a state with one more block whose targets are labels are between labels. -/
theorem ELt.emit {s : GenSf TM} (hok : ELt s) (b : Blob) (hb : ∀ t ∈ finTargets b.fin, t < s.g.bo + 1) :
    ELt (emitS s b) := by
  intro u t he
  show u < s.g.bo + 1 ∧ t < s.g.bo + 1
  rcases he.blk with ⟨b0, hb0, ht⟩ | ⟨c, hc, hk, e⟩
  · have hb0' : HoonMap.get (HoonMap.put s.g.blocks s.g.bo b) u = some b0 := hb0
    rw [HoonMap.get_put] at hb0'
    split at hb0'
    · next hu =>
      cases hb0'
      have := hb t ht
      omega
    · have := hok u t (Edge.of_blk hb0' ht); omega
  · have := hok u t (Or.inr ⟨c, hc, hk, e⟩); omega

/-- A block after a state with the same blocks and calls (the twin of `Jmps.emitOf`). -/
theorem EJ.emitOf {sa s : GenSf TM} {T : Nat → Prop} (hok : StOK s) (hg : s.g.blocks = sa.g.blocks)
    (hs : s.soft = sa.soft) (b : Blob) (hb : ∀ t ∈ finTargets b.fin, s.g.bo ≤ t ∨ T t) :
    EJ s.g.bo sa (emitS s b) T := (EJ.emit hok b hb).base hg hs

/-- A hop block, then ops in front of blocks (the twin of the pattern `(Jmps.emit ..).trans (Jmps.prepU ..)`). -/
theorem EJ.hopPrep {s s' : GenSf TM} (hok : StOK s) (th : Jmp) (hth : th.there < s.g.bo)
    (hso : s'.soft = s.soft) (K : Nat → List Pole)
    (hb : ∀ o, HoonMap.get (unpM s'.g) o =
      (HoonMap.get (unpM (emitS s ⟨[], [], Termin.hop th⟩).g) o).map fun b => ⟨b.par, K o ++ b.body, b.fin⟩) :
    EJ s.g.bo s s' (fun t => t = th.there) :=
  (EJ.emit hok (T := fun t => t = th.there) ⟨[], [], Termin.hop th⟩ (fun t ht => by
    simp [finTargets] at ht; exact Or.inr ht)).trans
    (EJ.prepU (s := emitS s ⟨[], [], Termin.hop th⟩) (s' := s')
      (hok.elt.emit _ (fun t ht => by simp [finTargets] at ht; omega)) (fun _ => False) hso K hb)
    (Nat.le_succ _) (fun _ hf => hf.elim)

/-- A way ends with an edge into its end. -/
theorem Before.last {s : GenSf TM} {o t x : Nat} (h : Before s o t x) : x = t ∨ ∃ y, Edge s y t := by
  induction h with
  | refl => exact Or.inl rfl
  | jmp hx hb hj _ ih =>
    rcases ih with e | e
    · exact Or.inr ⟨_, Or.inl ⟨_, _, hb, hj, e⟩⟩
    · exact Or.inr e
  | soft hx hc hk _ ih =>
    rcases ih with e | e
    · exact Or.inr ⟨_, Or.inr ⟨_, hc, hk, e⟩⟩
    · exact Or.inr e

/-- **The epilogue at its birth** (the premise `hep` of `BornP.born`): a block that nothing jumped to in `s`
(the epilogue, just emitted) is reached in `s'` by no other block below `n`, when the ways between the blocks
below `n` are ways of `s` (the frame of the run of the hinted formula, `EJ.pfr`). -/
theorem epi_fresh {s s' : GenSf TM} {n ep : Nat} (hP : PFr n s s') (hj : NoJmp s ep) (hep : ep < n) {o u : Nat}
    (hu : u < n) (hne : u ≠ ep) : ¬ Before s' o ep u := fun hb => by
  rcases (hP o ep u hu hep hb).last with e | ⟨y, hy⟩
  · exact hne e
  · exact hj.noEdge y hy

/-- **Two calls in a row, in the terms of the laws** (`BornP.seq` from `EJ`): the second call ran toward what
the first handed back (`th1`); what it hands back (`th2`) is a new block that nothing jumps to (`th_nojmp`), or
`th1` itself. -/
theorem BornP.seqE {n : Nat} {s1 s' : GenSf TM} {th1 th2 : Nat} (hok1 : EpiLt s1) (hn : n ≤ s1.g.bo)
    (h1 : BornP n s1 th1) (h2 : BornP s1.g.bo s' th2) (hR : RecFr s1.g.bo s1 s')
    (hE : EJ s1.g.bo s1 s' (fun t => t = th1))
    (hnew : s1.g.bo ≤ th2 ∨ th2 = th1) (hj : s1.g.bo ≤ th2 → NoJmp s' th2) : BornP n s' th2 := by
  refine BornP.seq (T1 := fun t => t = th1) hok1 hn h1 h2 hR hE.pfr ?_ (fun g hg => Or.inl hg)
  rcases Nat.lt_or_ge th2 s1.g.bo with a | a
  · have e : th2 = th1 := hnew.resolve_left (by omega)
    exact ThP.old hE.pfr e a
  · exact hE.thP a (hj a).noEdge

/-- **Two calls in a row** (the form of `EJ.trans` that the laws use): the target of the second call is what the
first handed back, an old target of the goal or a new block that nothing jumps to (`th_nojmp`). -/
theorem EJ.seq {n n1 : Nat} {s s1 s' : GenSf TM} {T : Nat → Prop} {th1 : Nat} (h1 : EJ n s s1 T)
    (h2 : EJ n1 s1 s' (fun t => t = th1)) (hn : n ≤ n1) (hnew : n ≤ th1 ∨ T th1)
    (hj : n ≤ th1 → NoJmp s1 th1) : EJ n s s' T :=
  h1.trans h2 hn (fun t h => by
    have h' : t = th1 := h
    rcases Nat.lt_or_ge th1 n with a | a
    · exact Or.inl ⟨by omega, by rw [h']; exact hnew.resolve_left (by omega)⟩
    · exact Or.inr ⟨by omega, by rw [h']; exact (hj a).noEdge⟩)

/-- **Two steps in a row, the second toward a goal with several targets** (`%pick`; `BornP.seqE` is the case of
one target): every target of the goal at or above `n` was free in `s1`, and `th0` is any label that was. -/
theorem BornP.seqP {n : Nat} {s1 s' : GenSf TM} {T1 : Nat → Prop} {th0 th2 : Nat} (hok1 : EpiLt s1)
    (hn : n ≤ s1.g.bo) (h0 : BornP n s1 th0) (h1 : ∀ g, T1 g → n ≤ g → BornP n s1 g)
    (h2 : BornP s1.g.bo s' th2) (hR : RecFr s1.g.bo s1 s') (hE : EJ s1.g.bo s1 s' T1)
    (hnew : s1.g.bo ≤ th2 ∨ T1 th2) (hj : s1.g.bo ≤ th2 → NoJmp s' th2) : BornP n s' th2 := by
  have hP := hE.pfr
  have hT : ThP s1.g.bo s1 s' T1 th2 := by
    rcases Nat.lt_or_ge th2 s1.g.bo with a | a
    · exact ThP.old hP (hnew.resolve_left (by omega)) a
    · exact hE.thP a (hj a).noEdge
  intro x c ep body hc hk ha hx
  by_cases hx1 : x < s1.g.bo
  · obtain ⟨c0, hc0, e1, e2⟩ := hR x c hx1 hc
    have hep : ep < s1.g.bo := hok1 x c0 hc0 (e1 ▸ hk) ep body (e2 ▸ ha)
    obtain ⟨d1, d2⟩ := h0 x c0 ep body hc0 (e1 ▸ hk) (e2 ▸ ha) hx
    refine ⟨fun hb => ?_, fun u hu hb => d2 u hu (hP x ep u (by omega) hep hb)⟩
    obtain ⟨g, hg, hbg⟩ := hT x ep hep hb
    rcases Nat.lt_or_ge g n with hg' | hg'
    · exact d2 g hg' hbg
    · exact (h1 g hg hg' x c0 ep body hc0 (e1 ▸ hk) (e2 ▸ ha) hx).1 hbg
  · obtain ⟨d1, d2⟩ := h2 x c ep body hc hk ha (by omega)
    exact ⟨d1, fun u hu => d2 u (by omega)⟩

/-- **A gate behind a call** (`+copy`, `+lerf`, `+kerf`): no call is born, the records of the old calls keep
kind and `aux`, and the gate hands back a new block that nothing jumps to, or the target it was given. -/
theorem BornP.gate {n : Nat} {s1 s' : GenSf TM} {th1 th2 : Nat} (hok1 : EpiLt s1) (hn : n ≤ s1.g.bo)
    (h1 : BornP n s1 th1) (hnone : ∀ x, s1.g.bo ≤ x → HoonMap.get s'.soft x = Option.none)
    (hR : RecFr s1.g.bo s1 s') (hE : EJ s1.g.bo s1 s' (fun t => t = th1))
    (hnew : s1.g.bo ≤ th2 ∨ th2 = th1) (hj : s1.g.bo ≤ th2 → NoJmp s' th2) : BornP n s' th2 :=
  BornP.seqE hok1 hn h1 (BornP.none hnone) hR hE hnew hj

/-- No deferred `%mean` is open at or above `n`: nothing to show. -/
theorem BornP.of_kin {n : Nat} {s' : GenSf TM} {th : Nat}
    (h : ∀ x c, n ≤ x → HoonMap.get s'.soft x = some c → c.kin ≠ 2) : BornP n s' th :=
  fun x c _ _ hc hk _ hx => absurd hk (h x c hx hc)

/-- No call is opened: none is born. -/
theorem BornP.keys {s s' : GenSf TM} (hs : SoftTop s)
    (hk : ∀ x, HoonMap.get s.soft x = Option.none → HoonMap.get s'.soft x = Option.none) (th : Nat) : BornP s.g.bo s' th :=
  BornP.none fun x hx => hk x (hs x hx)

/-- The calls are the same: none is born. -/
theorem BornP.same {s s' : GenSf TM} (hs : SoftTop s) (hso : s'.soft = s.soft) (th : Nat) : BornP s.g.bo s' th :=
  BornP.keys hs (fun x h => by rw [hso]; exact h) th

/-- A way of a state with the same blocks and calls. -/
theorem Before.same {s s' : GenSf TM} (hg : s'.g.blocks = s.g.blocks) (hso : s'.soft = s.soft) {o t x : Nat}
    (h : Before s' o t x) : Before s o t x := by
  induction h with
  | refl => exact Before.refl
  | jmp hx hb hj _ ih => exact Before.step hx (Edge.same hg hso (Or.inl ⟨_, _, hb, hj, rfl⟩)) ih
  | soft hx hc hk _ ih => exact Before.step hx (Edge.same hg hso (Or.inr ⟨_, hc, hk, rfl⟩)) ih

/-- To a state with the same blocks and calls. -/
theorem BornP.tail {n : Nat} {s s' : GenSf TM} {th : Nat} (h : BornP n s th) (hg : s'.g.blocks = s.g.blocks)
    (hso : s'.soft = s.soft) : BornP n s' th := fun x c ep body hc hk ha hx => by
  obtain ⟨d1, d2⟩ := h x c ep body (by rw [← hso]; exact hc) hk ha hx
  exact ⟨fun hb => d1 (hb.same hg hso), fun u hu hb => d2 u hu (hb.same hg hso)⟩

/-- `RecFr` reads the calls only. -/
theorem RecFr.base {n : Nat} {s s0 s' : GenSf TM} (h : RecFr n s0 s') (hso : s0.soft = s.soft) : RecFr n s s' :=
  fun x c' hx hc' => by rw [← hso]; exact h x c' hx hc'

/-- An old block that was free is free behind a block just emitted. -/
theorem BornP.emitOld {n : Nat} {s : GenSf TM} {th : Nat} (hok : StOK s) (h0 : BornP n s th) (hth : th < s.g.bo)
    (b : Blob) : BornP n (emitS s b) th := by
  have P := PFr.emit hok b
  intro x c ep body hc hk ha hx
  have hc' : HoonMap.get s.soft x = some c := hc
  have hep : ep < s.g.bo := hok.soft.epi x c hc' hk ep body ha
  obtain ⟨d1, d2⟩ := h0 x c ep body hc' hk ha hx
  exact ⟨fun hb => d1 (P x ep th hth hep hb),
    fun u hu hb => d2 u hu (P x ep u (by have := hok.key_lt hc'; omega) hep hb)⟩

/-- `BornP.gate` for a gate that leaves the calls as they are. -/
theorem BornP.gateS {n : Nat} {s1 s' : GenSf TM} {th1 th2 : Nat} (hok1 : StOK s1) (hn : n ≤ s1.g.bo)
    (h1 : BornP n s1 th1) (hso : s'.soft = s1.soft) (hE : EJ s1.g.bo s1 s' (fun t => t = th1))
    (hnew : s1.g.bo ≤ th2 ∨ th2 = th1) (hj : s1.g.bo ≤ th2 → NoJmp s' th2) : BornP n s' th2 :=
  BornP.gate hok1.epiLt hn h1 (fun x hx => by rw [hso]; exact hok1.soft_none hx)
    (RecFr.of_lt (fun o _ => by rw [hso])) hE hnew hj

/-- No edge of the state goes to a label at or above `bo-gen`: nothing jumps there. -/
theorem NoJmp.of_elt {s : GenSf TM} (h : ELt s) {t : Nat} (ht : s.g.bo ≤ t) : NoJmp s t :=
  ⟨fun o b hb hm => by have := (h o t (Edge.of_blk hb hm)).2; omega,
   fun o e he hk hm => by have := (h o t (Or.inr ⟨e, he, hk, hm⟩)).2; omega⟩

/-- `ELt` reads the blocks, the open calls and `bo-gen` only. -/
theorem ELt.same {s s' : GenSf TM} (h : ELt s) (hg : s'.g.blocks = s.g.blocks) (hso : s'.soft = s.soft)
    (hbo : s'.g.bo = s.g.bo) : ELt s' := fun u t he => by
  have := h u t (he.same hg hso); rw [hbo]; exact this

theorem EpiLt.same {s s' : GenSf TM} (h : EpiLt s) (hso : s'.soft = s.soft) (hbo : s'.g.bo = s.g.bo) : EpiLt s' :=
  fun o e he hk ep body ha => by rw [hbo]; exact h o e (by rw [← hso]; exact he) hk ep body ha

theorem Lite.same {s s' : GenSf TM} (h : Lite s) (hg : s'.g.blocks = s.g.blocks) (hso : s'.soft = s.soft)
    (hbo : s'.g.bo = s.g.bo) : Lite s' :=
  ⟨h.elt.same hg hso hbo, h.top.same hso hbo, h.epi.same hso hbo⟩

/-- A target of the steps so far, seen from the base `n`: a target of the goal, or a new label that nothing jumps
to. -/
def TgtOK (n : Nat) (s : GenSf TM) (T : Nat → Prop) (t : Nat) : Prop := (n ≤ t ∨ T t) ∧ (n ≤ t → NoJmp s t)

/-- A new label of a good state is such a target. -/
theorem TgtOK.of_ge {n : Nat} {s : GenSf TM} (hok : StOK s) (T : Nat → Prop) {t : Nat} (hn : n ≤ s.g.bo)
    (ht : s.g.bo ≤ t) : TgtOK n s T t := ⟨Or.inl (Nat.le_trans hn ht), fun _ => NoJmp.of_ge hok ht⟩

/-- `EJ.seq` toward such a target. -/
theorem EJ.seqT {n n1 : Nat} {s s1 s' : GenSf TM} {T : Nat → Prop} {th1 : Nat} (h1 : EJ n s s1 T)
    (h2 : EJ n1 s1 s' (fun t => t = th1)) (hn : n ≤ n1) (ht : TgtOK n s1 T th1) : EJ n s s' T :=
  h1.seq h2 hn ht.1 ht.2

end Formalization.SkaModel.RunSpec
