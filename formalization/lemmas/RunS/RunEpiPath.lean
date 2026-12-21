import lemmas.RunS.RunHop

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
   a row.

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
theorem BornP.seq {n : Nat} {s1 s' : GenSf TM} {T1 : Nat → Prop} {th1 th2 : Nat} (hok1 : StOK s1)
    (hn : n ≤ s1.g.bo) (h1 : BornP n s1 th1) (h2 : BornP s1.g.bo s' th2) (hR : RecFr s1.g.bo s1 s')
    (hP : PFr s1.g.bo s1 s') (hT : ThP s1.g.bo s1 s' T1 th2) (hT1 : ∀ g, T1 g → g = th1 ∨ g < n) :
    BornP n s' th2 := by
  intro x c ep body hc hk ha hx
  by_cases hx1 : x < s1.g.bo
  · obtain ⟨c0, hc0, e1, e2⟩ := hR x c hx1 hc
    have hep : ep < s1.g.bo := hok1.soft.epi x c0 hc0 (e1 ▸ hk) ep body (e2 ▸ ha)
    obtain ⟨d1, d2⟩ := h1 x c0 ep body hc0 (e1 ▸ hk) (e2 ▸ ha) hx
    refine ⟨fun hb => ?_, fun u hu hb => d2 u hu (hP x ep u (by omega) hep hb)⟩
    obtain ⟨g, hg, hbg⟩ := hT x ep hep hb
    rcases hT1 g hg with rfl | hg'
    · exact d1 hbg
    · exact d2 g hg' hbg
  · obtain ⟨d1, d2⟩ := h2 x c ep body hc hk ha (by omega)
    exact ⟨d1, fun u hu => d2 u (by omega)⟩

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

end Formalization.SkaModel.RunSpec
