import lemmas.RunS.RunBlkCelCopy
import lemmas.RunS.RunLaxOrd
import lemmas.RunS.RunFamLerf

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]
variable {blQ : Type} {blT : Formalization.SkaModel.Frame → blQ} {blO : Formalization.SkaModel.Frame → Formalization.SkaModel.Frame} {blG : Formalization.SkaModel.Trace → Prop} [Formalization.SkaModel.RunSpec.BlurAt blT blO blG]

/-! # The law of `+lerf` (track RN1, 2026-12-15)

`+lerf` (Hoon line 4896) is called by the case `[%6 p q r]` of `+run` toward `[%next laz th]` when an entry of
`laz` asks for something.  It takes one need `l` of the product (`+lax-ord` of what the entries want and of the
lays of the two branches, in new registers), emits a block that hops to `th`, lets every lazy block of `laz` read
its need from `l` (the walk of `RunLerfGate.lean`), merges `l` with the sure need of `laz` and puts the moves of
the merge into the new block.  It hands back a goal with that one sure need and no entry.

* `lerfGate_bunt`, `ents_filter_one`, `glueF`, `lazyRegs_parts`, `fillReq_nolook`, `entryRel_more`: small facts.
* `lerf_open`: `+lerf` as its steps.
* `LerfPost`: what `+lerf` leaves.  Its field `run` is law L6 with riders: the run of the new code from the new
  block, with the one sure need met for a noun `v` that has the parts of the shape, is the run of the old code
  from `th` with the lazy need met for `v`, in some form.
* `lerf_law`: **the law of `+lerf`**, in a state with no soft call open.
-/

set_option maxRecDepth 8000

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.Raw.SectCountCheck
open Formalization.Compiler (TreapMap)
open Lazy

variable {σ : Type}
variable {gul : Noun}

/-! ## 1. Small facts -/

/-- The gate of `+lerf` at a sure part that asks for nothing does nothing. -/
theorem lerfGate_bunt (l : Need) (o : Nat) (g : Gen TM) : lerfGate l o (Sure.bunt : Sure LS) g = some ((), g) := by
  have e : HoonSet.toList (HoonSet.empty : LS) = [] :=
    List.eq_nil_iff_forall_not_mem.2 (fun a => HoonSet.mem_empty a)
  have hs : sureRequireLook (Sure.bunt : Sure LS) g = some ((Need.none, []), g) := by
    rw [sureRequireLook_eq]
    show lookFold (looks (HoonSet.empty : LS)) (Need.none, []) g = _
    rw [looks_empty]; rfl
  unfold lerfGate
  simp only [bind, StateT.bind, hs]
  rfl

/-- Under (TAG) the requests of the entries at the block of an entry are the one request of that entry. -/
theorem ents_filter_one (v : Noun) (f : Form) : ∀ (ents : List (LazyEnt LS)), (ents.map (fun e => e.o)).Nodup →
    ∀ e ∈ ents, (ents.map fun e => (⟨e.o, e.sure, v, f⟩ : Req)).filter (·.o == e.o) = [⟨e.o, e.sure, v, f⟩]
  | [], _, e, he => by cases he
  | a :: rest, hnd, e, he => by
    obtain ⟨ha, hr⟩ := List.nodup_cons.1 hnd
    rw [List.map_cons]
    rcases List.mem_cons.1 he with rfl | he'
    · have hnil : (rest.map fun e' => (⟨e'.o, e'.sure, v, f⟩ : Req)).filter (·.o == e.o) = [] :=
        filter_o_nil (fun q hq => by
          obtain ⟨e', he', rfl⟩ := List.mem_map.1 hq
          exact fun heq => ha (List.mem_map.2 ⟨e', he', heq⟩))
      have := filter_cons_eq (⟨e.o, e.sure, v, f⟩ : Req) (rest.map fun e' => (⟨e'.o, e'.sure, v, f⟩ : Req))
      exact this.trans (congrArg (List.cons _) hnil)
    · have hne : a.o ≠ e.o := fun heq => ha (List.mem_map.2 ⟨e, he', heq.symm⟩)
      have := filter_cons_ne (q := (⟨a.o, a.sure, v, f⟩ : Req))
        (l := rest.map fun e' => (⟨e'.o, e'.sure, v, f⟩ : Req)) (x := e.o) hne
      exact this.trans (ents_filter_one v f rest hr e he')

/-- The form that is `F e.o` on the registers of each entry `e` and `d` elsewhere. -/
def glueF (F : Nat → Form) : List (LazyEnt LS) → Form → Form
  | [], d => d
  | e :: es, d =>
    ⟨fun x => if x ∈ flattenNeed e.sure.ned then (F e.o).isWhole x else (glueF F es d).isWhole x,
     fun x => if x ∈ flattenNeed e.sure.ned then (F e.o).rest x else (glueF F es d).rest x⟩

theorem glueF_out (F : Nat → Form) (d : Form) (x : Nat) : ∀ (es : List (LazyEnt LS)),
    (∀ e ∈ es, x ∉ flattenNeed e.sure.ned) →
    (glueF F es d).isWhole x = d.isWhole x ∧ (glueF F es d).rest x = d.rest x
  | [], _ => ⟨rfl, rfl⟩
  | e :: es, h => by
    have h1 : x ∉ flattenNeed e.sure.ned := h e (by simp)
    have ih := glueF_out F d x es (fun e' he' => h e' (by simp [he']))
    constructor
    · show (if x ∈ flattenNeed e.sure.ned then _ else _) = _
      rw [if_neg h1]; exact ih.1
    · show (if x ∈ flattenNeed e.sure.ned then _ else _) = _
      rw [if_neg h1]; exact ih.2

theorem glueF_in (F : Nat → Form) (d : Form) (x : Nat) : ∀ (es : List (LazyEnt LS)),
    es.Pairwise (fun a b => ∀ y ∈ flattenNeed a.sure.ned, y ∉ flattenNeed b.sure.ned) →
    ∀ e ∈ es, x ∈ flattenNeed e.sure.ned →
    (glueF F es d).isWhole x = (F e.o).isWhole x ∧ (glueF F es d).rest x = (F e.o).rest x
  | [], _, e, he, _ => by cases he
  | a :: es, hp, e, he, hx => by
    obtain ⟨ha, hr⟩ := List.pairwise_cons.1 hp
    rcases List.mem_cons.1 he with rfl | he'
    · constructor
      · show (if x ∈ flattenNeed e.sure.ned then _ else _) = _
        rw [if_pos hx]
      · show (if x ∈ flattenNeed e.sure.ned then _ else _) = _
        rw [if_pos hx]
    · have h1 : x ∉ flattenNeed a.sure.ned := fun h => ha e he' x h hx
      have ih := glueF_in F d x es hr e he' hx
      constructor
      · show (if x ∈ flattenNeed a.sure.ned then _ else _) = _
        rw [if_neg h1]; exact ih.1
      · show (if x ∈ flattenNeed a.sure.ned then _ else _) = _
        rw [if_neg h1]; exact ih.2

/-- The registers of a need named once: those of the sure part, those of each entry, and no register in two of
these. -/
theorem lazyRegs_parts (laz : Lazy LS) (h : (lazyRegs laz).Nodup) :
    (flattenNeed laz.sure.ned).Nodup ∧ (∀ e ∈ laz.ents, (flattenNeed e.sure.ned).Nodup) ∧
    laz.ents.Pairwise (fun a b => ∀ y ∈ flattenNeed a.sure.ned, y ∉ flattenNeed b.sure.ned) ∧
    ∀ e ∈ laz.ents, ∀ y ∈ flattenNeed e.sure.ned, y ∉ flattenNeed laz.sure.ned := by
  have e : lazyRegs laz = flattenNeed laz.sure.ned ++ laz.ents.flatMap (fun e => flattenNeed e.sure.ned) := by
    unfold lazyRegs
    rw [about_eq, List.flatMap_cons]
    unfold entries
    rw [List.flatMap_map]
  rw [e] at h
  obtain ⟨h1, h2, h3⟩ := List.nodup_append.1 h
  unfold List.Nodup at h2
  rw [List.pairwise_flatMap] at h2
  refine ⟨h1, fun e he => h2.1 e he, ?_, ?_⟩
  · exact h2.2.imp (fun hab y hy hy' => hab y hy y hy' rfl)
  · intro e he y hy hy'
    exact h3 y hy' y (List.mem_flatMap.2 ⟨e, he, hy⟩) rfl

/-- A request without looks is the request of its need. -/
theorem fillReq_nolook (m : Regs) (o : Nat) (l : Need) (v : Noun) (f : Form) :
    fillReq m ⟨o, ⟨l, HoonSet.empty⟩, v, f⟩ = fillNeed f l v m := by
  have h : (HoonSet.toList (HoonSet.empty : LS)).all (fun a => (slot? a v).isSome) = true := by
    rw [List.all_eq_true]; intro a ha; exact absurd ha (HoonSet.mem_empty a)
  show (if (HoonSet.toList (HoonSet.empty : LS)).all (fun a => (slot? a v).isSome) then
    fillNeed f l v m else none) = _
  rw [if_pos h]

/-- **A request more on the reference side.**  The need `l` lies in registers from `N` up, apart from the
requests `M`, and the noun fits it.  An entry that holds with the request of `l` after the first request holds
without it, below `N`, and the store of the code side has in the registers of `l` what the request puts there. -/
theorem entryRel_more {N N' : Nat} (hNN : N ≤ N') {l : Need} {ml : Regs} {cf : Form} {v : Noun} {o : Nat}
    (hl : ∀ y ∈ flattenNeed l, N ≤ y ∧ y < N') (hml : fillNeed cf l v HoonMap.empty = some ml)
    (q1 : Req) (M : List Req) (hM : ∀ q ∈ M, ∀ y ∈ flattenNeed q.sur.ned, y ∉ flattenNeed l)
    (O : Oracle σ) (scry : Noun) (K : List Pole) (st : σ) (tr : Trace) (a a' : Regs) (rqs' : List Req)
    (h : EntryRel O scry N' (fun _ => True) K st tr
      (fills a (q1 :: ⟨o, ⟨l, HoonSet.empty⟩, v, cf⟩ :: M)) a' rqs') :
    EntryRel O scry N (Pin l ml) K st tr (fills a (q1 :: M)) a' rqs' := by
  have hfit : fits l v = true := by
    rw [← fillNeed_isSome cf l v HoonMap.empty, hml]; rfl
  have key : (fills a (q1 :: M) = none ∧ fills a (q1 :: ⟨o, ⟨l, HoonSet.empty⟩, v, cf⟩ :: M) = none) ∨
      ∃ y x, fills a (q1 :: M) = some y ∧ fills a (q1 :: ⟨o, ⟨l, HoonSet.empty⟩, v, cf⟩ :: M) = some x ∧
        Agree N y x ∧ Pin l ml x := by
    rw [fills_cons, fills_cons]
    cases e1 : fillReq a q1 with
    | none => exact Or.inl ⟨rfl, rfl⟩
    | some a1 =>
      show (fills a1 M = none ∧ fills a1 (⟨o, ⟨l, HoonSet.empty⟩, v, cf⟩ :: M) = none) ∨
        ∃ y x, fills a1 M = some y ∧ fills a1 (⟨o, ⟨l, HoonSet.empty⟩, v, cf⟩ :: M) = some x ∧
          Agree N y x ∧ Pin l ml x
      have hs := fillNeed_isSome cf l v a1
      rw [hfit] at hs
      obtain ⟨a1x, e2⟩ := Option.isSome_iff_exists.1 hs
      have e2' : fillReq a1 ⟨o, ⟨l, HoonSet.empty⟩, v, cf⟩ = some a1x := by rw [fillReq_nolook]; exact e2
      rw [fills_cons, e2']
      show (fills a1 M = none ∧ fills a1x M = none) ∨
        ∃ y x, fills a1 M = some y ∧ fills a1x M = some x ∧ Agree N y x ∧ Pin l ml x
      have hA : Agree N a1 a1x := fun y hy =>
        fills_get [⟨o, ⟨l, HoonSet.empty⟩, v, cf⟩] a1 a1x (by rw [fills_cons, e2']; rfl) y (fun q hq hin => by
          rw [List.mem_singleton.1 hq] at hin
          have := (hl y hin).1
          omega)
      have hfr := FRel.fills (N := N) M hA
      cases e3 : fills a1 M with
      | none =>
        rw [e3] at hfr
        cases e4 : fills a1x M with
        | none => exact Or.inl ⟨rfl, rfl⟩
        | some z => rw [e4] at hfr; exact hfr.elim
      | some y =>
        rw [e3] at hfr
        obtain ⟨x, e4, hAx⟩ := FRel.some_left hfr
        refine Or.inr ⟨y, x, rfl, e4, hAx, fun z hz => ?_⟩
        rw [fills_get M a1x x e4 z (fun q hq hin => hM q hq z hin hz)]
        exact fillNeed_rel cf l v a1 HoonMap.empty a1x ml e2 hml z (Or.inl hz)
  unfold EntryRel at h ⊢
  rcases key with ⟨k1, k2⟩ | ⟨y, x, k1, k2, hA, hP⟩
  · rw [k1]; rw [k2] at h; exact h
  · rw [k1]; rw [k2] at h
    obtain ⟨m2', m3', e1, e2, hA3, _⟩ := h
    exact ⟨m2', m3', e1, e2, Agree.trans hA (hA3.le hNN), fun z hz => by
      rw [hA3 z (hl z hz).2]; exact hP z hz⟩

/-- The shape that `+lerf` takes is `+lax-ord` of a want and the lays of the two branches. -/
theorem loOf_parts {laz : Lazy LS} {q r : Nomm} {lo : NeedOrd} (hlo : loOf laz q r = some lo) :
    ∃ w a b, layOf q Lay.p = some a ∧ layOf r Lay.p = some b ∧ lo = laxOrd w a b := by
  unfold loOf at hlo
  cases ew : lazyWant (⟨Sure.bunt, laz.ents⟩ : Lazy LS) with
  | none => rw [ew] at hlo; cases hlo
  | some w =>
    rw [ew] at hlo
    cases ea : layOf q Lay.p with
    | none => rw [ea] at hlo; cases hlo
    | some a =>
      rw [ea] at hlo
      cases eb : layOf r Lay.p with
      | none => rw [eb] at hlo; cases hlo
      | some b =>
        rw [eb] at hlo
        simp only [Option.bind_some, Option.map_some, Option.some.injEq] at hlo
        exact ⟨w, a, b, rfl, rfl, hlo.symm⟩

/-! ## 2. `+lerf` as its steps -/

/-- **`+lerf` is its steps**: the shape, the one need in new registers, the hop block, the walk over the entries,
the merge with the sure need, and the moves of the merge in the hop block. -/
theorem lerf_open {s : GenSf TM} {laz : Lazy LS} {th : Jmp} {q r : Nomm} {res : Option (NextL LS)} {g' : Gen TM}
    (h : lerf ⟨laz, th⟩ q r s.g = some (res, g')) (hd : s.g.drop = false) :
    ∃ lo l g1 g3 ned K g4, loOf laz q r = some lo ∧ needOrdAllocRegs lo s.g = some (l, g1) ∧
      walkEnts (lerfGate l) laz.ents (hopS ⟨g1, s.soft, s.sofp⟩ th).g = some ((), g3) ∧
      copyNeed laz.sure.ned l [] g3 = some ((ned, K), g4) ∧ addOps g1.bo K g4 = some ((), g') ∧
      res = some ⟨⟨⟨ned, laz.sure.lok⟩, []⟩, jmp0 g1.bo⟩ := by
  unfold lerf at h
  dsimp only at h
  obtain ⟨lo, g0, hlo, h⟩ := bindC_some h
  have hlo' : (loOf laz q r).map (fun a => (a, s.g)) = some (lo, g0) := hlo
  cases elo : loOf laz q r with
  | none => rw [elo] at hlo'; cases hlo'
  | some lo' =>
    rw [elo] at hlo'
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hlo'
    obtain ⟨rfl, rfl⟩ := hlo'
    obtain ⟨l, g1, hal, h⟩ := bindC_some h
    have hd1 : g1.drop = false := by rw [(alloc_sem _ _ _ _ hal).1]; exact hd
    obtain ⟨o, g2, hem, h⟩ := bindC_some h
    obtain ⟨rfl, rfl⟩ := emitC_inv hem hd1
    obtain ⟨gg, g2', hget, h⟩ := bindC_some h
    have hget' : some (({ g1 with bo := g1.bo + 1, blocks := HoonMap.put g1.blocks g1.bo ⟨[], [], Termin.hop th⟩ } : Gen TM),
        ({ g1 with bo := g1.bo + 1, blocks := HoonMap.put g1.blocks g1.bo ⟨[], [], Termin.hop th⟩ } : Gen TM)) =
          some (gg, g2') := hget
    cases hget'
    rw [if_neg (by show ¬ g1.drop = true; rw [hd1]; simp)] at h
    obtain ⟨u, g3, hw, h⟩ := bindC_some h
    unfold walkLazy at hw
    obtain ⟨u1, g2a, hb, hw⟩ := bindC_some hw
    have hb' : lerfGate l g1.bo (Sure.bunt : Sure LS)
        ({ g1 with bo := g1.bo + 1, blocks := HoonMap.put g1.blocks g1.bo ⟨[], [], Termin.hop th⟩ } : Gen TM) =
          some (u1, g2a) := hb
    rw [lerfGate_bunt] at hb'
    cases hb'
    obtain ⟨⟨ned, ops⟩, g4, hc, h⟩ := bindC_some h
    obtain ⟨u2, g5, ha, h⟩ := bindC_some h
    obtain ⟨rfl, rfl⟩ := pureC_some h
    exact ⟨_, l, g1, g3, ned, ops, g4, rfl, hal, hw, hc, ha, rfl⟩

/-! ## 3. The law -/

/-- **What `+lerf` leaves** (Hoon line 4896), from the state `s` to `s'`, for the `next` of the need `laz` and the
target `th`, with the shape `lo` and the `next` handed back. -/
structure LerfPost (s s' : GenSf TM) (laz : Lazy LS) (th : Jmp) (lo : NeedOrd) (nex' : NextL LS) (gul : Noun := A 0) : Prop where
  ok : StOK s'
  soft : s'.soft = s.soft
  /-- a soft label that is no entry of the need is the same -/
  sofp_old : ∀ x, (∀ q ∈ entries (A 0) laz whole, q.o ≠ x) → HoonMap.get s'.sofp x = HoonMap.get s.sofp x
  /-- a soft label behind is a soft label before, with the same part (since 2026-12-21, run 33) -/
  sofp_sub : ∀ l p, HoonMap.get s'.sofp l = some p → HoonMap.get s.sofp l = some p
  /-- no entry of the need is at a soft label behind: the gate retires the label (since 2026-12-21, run 34) -/
  sofp_in : ∀ q ∈ entries (A 0) laz whole, HoonMap.get s'.sofp q.o = none
  /-- the registers of the ops put in front of the block of a bond (since 2026-12-21, run 34, for (BOND-POS)):
  each is new or a register of an entry of the need at a soft label of the call -/
  breg : ∀ j c, HoonMap.get s.soft j = some c → ∀ b b', HoonMap.get (unpM s.g) j = some b →
    HoonMap.get (unpM s'.g) j = some b' → ∃ K, b'.body = K ++ b.body ∧
      ∀ p ∈ K, ∀ y ∈ Opt.poleRegs p, s.g.re ≤ y ∨
        ∃ q ∈ entries (A 0) laz whole, ∃ sp, HoonMap.get s.sofp q.o = some sp ∧ sp.o = j ∧
          y ∈ flattenNeed q.sur.ned
  /-- the `next` handed back: the new block, a sure need with the looks of the old one, no entry -/
  th_eq : nex'.th = jmp0 s.g.bo
  ents : nex'.laz.ents = []
  lok : nex'.laz.sure.lok = laz.sure.lok
  bo_lt : s.g.bo < s'.g.bo
  re_le : s.g.re ≤ s'.g.re
  tags : ∀ x, x < s.g.bo → HoonMap.get s'.g.tags x = HoonMap.get s.g.tags x
  /-- an old block that holds no entry of the need, and is not the block of the bond of the soft call of an
  entry of the need, has the same open code -/
  frame : ∀ x, x < s.g.bo → (∀ q ∈ entries (A 0) laz whole, q.o ≠ x) → ¬ SoftBlk s laz x →
    HoonMap.get (unpM s'.g) x = HoonMap.get (unpM s.g) x
  /-- every old block stays, with its parameters -/
  keep : ∀ x b, HoonMap.get (unpM s.g) x = some b → ∃ b', HoonMap.get (unpM s'.g) x = some b' ∧ b'.par = b.par
  /-- (FRONT), since 2026-12-23 (run 44): an old block that holds no entry of the need keeps its parameters and
  its terminator and gets ops only in front (the block of a bond gets the moves of the walk in front) -/
  front : ∀ x b, HoonMap.get (unpM s.g) x = some b → (∀ q ∈ entries (A 0) laz whole, q.o ≠ x) →
    ∃ K, HoonMap.get (unpM s'.g) x = some ⟨b.par, K ++ b.body, b.fin⟩
  /-- the new block has no parameters -/
  blk : ∃ b, HoonMap.get (unpM s'.g) s.g.bo = some b ∧ b.par = []
  /-- the registers of the need handed back are new or those of the old sure need, none twice, none a proxy -/
  regs : ∀ x ∈ flattenNeed nex'.laz.sure.ned, (s.g.re ≤ x ∨ x ∈ flattenNeed laz.sure.ned) ∧ x < s'.g.re
  nodup : (flattenNeed nex'.laz.sure.ned).Nodup
  ncond : ∀ x ∈ flattenNeed nex'.laz.sure.ned, HoonMap.get s'.g.cond x = none
  /-- a new proxy has the tag of the block of an entry of the need, or of the block of the bond of the soft call
  that an entry of the need is a label of -/
  cond : ∀ k e, HoonMap.get s'.g.cond k = some e → HoonMap.get s.g.cond k = some e ∨
    (s.g.re ≤ k ∧ ∃ q ∈ entries (A 0) laz whole, HoonMap.get s.g.tags q.o = some e.2 ∨
      ∃ p, HoonMap.get s.sofp q.o = some p ∧ HoonMap.get s.g.tags p.o = some e.2)
  /-- an old proxy is the same -/
  cond_old : ∀ k, k < s.g.re → HoonMap.get s'.g.cond k = HoonMap.get s.g.cond k
  lax : laxIn false nex'.laz.sure.ned = true
  norm : NoPNN nex'.laz.sure.ned
  normB : NoBNN nex'.laz.sure.ned
  /-- law L6 with riders: from the new block with the one sure need met for `v` in the form `f`, as from `th`
  with the lazy need met for `v` in some form, for a noun that has the parts of the shape, when no other request
  is at a soft label that an entry of the need is at -/
  run : ∀ {σ : Type} (w : World σ) (v : Noun) (f : Form) (rs : List Rider), WOld w s (laz :: rs.map (·.1)) →
    NeedsOK s (rs.map (·.1)) → RidersApart ((laz, A 0, whole) :: rs) →
    LabApart s laz (ridersE rs ++ w.frames) → hasPartsOrd lo v = true →
    ∃ f', RunS (gul := gul) w s' (jmp0 s.g.bo) (riders s.g.bo ((nex'.laz, v, f) :: rs)) =
      RunS (gul := gul) w s th (riders th.there ((laz, v, f') :: rs))
  /-- (JUMPS), since 2026-12-17: the new block hops to the target; a step at an entry makes no jump to an old
  block that was no jump target -/
  jumps : Jmps s s' (fun t => t = th.there)
  /-- (EPI-DOM), since 2026-12-21 (run 34): the frame of the edges.  The new block hops to the target; the new
  blocks of the walk (`+meet-lax`) have their homes in the blocks that the walk cut -/
  edges : EJ s.g.bo s s' (fun t => t = th.there)
  /-- nothing jumps to the new block (since 2026-12-21, run 34) -/
  nojmp : NoJmp s' s.g.bo
  /-- (DEFS) and (ONCE), since 2026-12-17: what `+lerf` writes is new or a register of the need; nothing writes
  a register of the need handed back -/
  defs : Defs s s' (fun x => x ∈ lazyRegs laz)
  once : ∀ x ∈ flattenNeed nex'.laz.sure.ned, NoDef s' x
  /-- (HOME), since 2026-12-22 (run 38): `+lerf` as a step of the families (`FamP`, `RunFamDef.lean`): from
  (FAM-HOME), (GOAL-FREE) and (PEND-FAM) of the goal's need, the same of the need handed back, and the frame of
  the families.  Proved by `lerf_famP` (`RunFamLerf.lean`) around the walk. -/
  fam : FamP s s' laz nex'.laz
  /-- (NAMES), since 2026-12-22 (run 38, second part): an old register that is none of the need and is quiet at
  an old block that holds no entry of the need is quiet there behind `+lerf` -/
  names : Names s s' (fun x => x ∈ lazyRegs laz) (fun o => ∃ q ∈ entries (A 0) laz whole, q.o = o)
  /-- (BLK-SHAPE), since 2026-12-23 (run 43) -/
  shape : BlkShape s → BlkShape s'
  /-- (CEL-KEEP), (CEL-G), since 2026-12-23 (run 46): an old guarded block stays one (the gates run at the
  blocks of the entries, guarded by (G) of the goal); the new block holds moves only -/
  celKeep : CelKeep s s'
  parKeep : ParKeep s s'
  cel_o : CelLab s' s.g.bo

/-- **The law of `+lerf`** (Hoon line 4896), whatever soft calls are open, for a `next` that is a goal of the
state and has no entry at a soft label, with (TAG), (LAXIN) and no pair of two `%none`s in its sure need. -/
theorem lerf_law {s : GenSf TM} {laz : Lazy LS} {th : Jmp} {q r : Nomm} {res : Option (NextL LS)} {g' : Gen TM}
    (h : lerf ⟨laz, th⟩ q r s.g = some (res, g')) (hns : NoSoftEnt s laz) (hok : StOK s) (hG : GoalN s laz th)
    (hkeys : KeysOK laz) (hlax : laxOK laz = true) (hnorm : NoPNN laz.sure.ned)
    (hnormB : NoBNN laz.sure.ned) :
    ∃ lo nex', loOf laz q r = some lo ∧ res = some nex' ∧ LerfPost (gul := gul) s ⟨g', s.soft, s.sofp⟩ laz th lo nex' := by
  obtain ⟨lo, l, g1, g3, ned, K, g4, hlo, hal, hw, hc, ha, rfl⟩ := lerf_open h hok.nodrop
  refine ⟨lo, _, hlo, rfl, ?_⟩
  -- the one need, in new registers
  obtain ⟨hg1, hre1, hlnd, hlreg, hlord, hlnorm⟩ := alloc_sem lo s.g g1 l hal
  have hbo1 : g1.bo = s.g.bo := by rw [hg1]
  have hc1 : g1.cond = s.g.cond := by rw [hg1]
  have ht1 : g1.tags = s.g.tags := by rw [hg1]
  have hU1 : unpM g1 = unpM s.g := by rw [hg1]; rfl
  rw [hbo1] at ha
  have hok1 : StOK (⟨g1, s.soft, s.sofp⟩ : GenSf TM) := by
    rw [hg1]; exact StOK_prep hok (Prep.re s.g _ hre1) (fun _ p hp => by cases hp) (NoPl.nil _)
  -- the hop block
  obtain ⟨bt, hbt, hpar⟩ := hG.th_blk
  have ht : th.there < s.g.bo := unpM_lt hok (by rw [hbt]; rfl)
  obtain ⟨bt0, hbt0⟩ : ∃ b : Blob, b = renBlob (unproxy s.g.cond) ⟨[], [], Termin.hop th⟩ := ⟨_, rfl⟩
  have hp0 : bt0.par = [] := by rw [hbt0]; rfl
  have hj0 : ∀ j ∈ Opt.getJmps bt0.fin, j.there = th.there ∧ j.args = [] := by
    intro j hj
    rw [hbt0] at hj
    simp only [renBlob, renFin, Opt.getJmps, List.mem_singleton] at hj
    subst hj
    exact ⟨rfl, by simp [renJmp, hG.th_args]⟩
  obtain ⟨s2, hs2⟩ : ∃ s2 : GenSf TM, s2 = hopS ⟨g1, s.soft, s.sofp⟩ th := ⟨_, rfl⟩
  rw [← hs2] at hw
  have hre2 : s2.g.re = g1.re := by rw [hs2]; rfl
  have hbo2 : s2.g.bo = s.g.bo + 1 := by rw [hs2]; show g1.bo + 1 = _; rw [hbo1]
  have hc2 : s2.g.cond = s.g.cond := by rw [hs2]; exact hc1
  have ht2 : s2.g.tags = s.g.tags := by rw [hs2]; exact ht1
  have hok2 : StOK s2 := by
    rw [hs2]
    exact StOK_emit hok1 _ (by simp [finTargets]; omega) (by simp [Opt.blockDefs])
      (by simp [Opt.finRegs, Opt.jmpRegs, hG.th_args]) (by simp [finTargets]; exact hG.th_soft)
  have U2 : ∀ x, HoonMap.get (unpM s2.g) x =
      if x = s.g.bo then some bt0 else HoonMap.get (unpM s.g) x := by
    intro x
    have := get_unpM_emitS (⟨g1, s.soft, s.sofp⟩ : GenSf TM) ⟨[], [], Termin.hop th⟩ x
    rw [hs2, hbt0]
    show HoonMap.get (unpM (emitS ⟨g1, s.soft, s.sofp⟩ ⟨[], [], Termin.hop th⟩).g) x = _
    rw [this]
    show (if x = g1.bo then some (renBlob (unproxy g1.cond) _) else HoonMap.get (unpM g1) x) = _
    rw [hbo1, hc1, hU1]
  -- the entries
  obtain ⟨hsnd, hend, hepw, hesn⟩ := lazyRegs_parts laz hG.nodup
  have hk : (laz.ents.map (fun e => e.o)).Nodup := by
    have := hkeys
    unfold KeysOK entries at this
    rw [List.map_map] at this
    exact this
  have hentlt : ∀ e ∈ laz.ents, e.o < s.g.bo := fun e he =>
    (hG.ent ⟨e.o, e.sure, A 0, whole⟩ (List.mem_map.2 ⟨e, he, rfl⟩)).lt hok
  -- no entry is at the block of a bond
  have hentso : ∀ e ∈ laz.ents, HoonMap.get s.soft e.o = none := fun e he => by
    rcases hG.ent ⟨e.o, e.sure, A 0, whole⟩ (List.mem_map.2 ⟨e, he, rfl⟩) with ⟨_, h⟩ | h
    · exact h
    · rw [hns e he] at h; cases h
  have hentreg : ∀ e ∈ laz.ents, ∀ y ∈ flattenNeed e.sure.ned, y ∈ lazyRegs laz := fun e he y hy =>
    mem_lazyRegs.2 (Or.inr ⟨⟨e.o, e.sure, A 0, whole⟩, List.mem_map.2 ⟨e, he, rfl⟩, hy⟩)
  have hsnreg : ∀ y ∈ flattenNeed laz.sure.ned, y ∈ lazyRegs laz := fun y hy => mem_lazyRegs.2 (Or.inl hy)
  have hlaxe : ∀ e ∈ laz.ents, laxIn false e.sure.ned = true := (laxOK_iff.1 hlax).2
  have hlaxs : laxIn false laz.sure.ned = true := (laxOK_iff.1 hlax).1
  -- the walk
  have wpre : WPre s.g.re l s2.g laz.ents :=
    ⟨hok2.gok, by rw [hre2]; exact hre1, fun y hy => by rw [hre2]; exact hlreg y hy, hk,
      fun e he => by rw [hbo2]; exact Nat.lt_succ_of_lt (hentlt e he),
      fun e he y hy => ⟨hG.regs y (hentreg e he y hy), by rw [hc2]; exact hG.ncond y (hentreg e he y hy)⟩,
      hend, hlaxe, fun y hy => by rw [hc2]; exact cond_none_of_ge hok (hlreg y hy).1,
      fun e he y hy => by
        rw [hs2]
        exact NoDB.emitS (s := ⟨g1, s.soft, s.sofp⟩)
          (by rw [hg1]; exact fun o b hb => (hG.once y (hentreg e he y hy)).blk_raw hb) _
          (by simp [Opt.blockDefs]),
      hepw⟩
  obtain ⟨sw, SW, DW⟩ := lerfWalk_law (N := s.g.re) laz.ents s2.g g3 hw wpre
  have ok3 : GOK g3 := sw.ok hok2.gok
  have h3re : g1.re ≤ g3.re := by have := sw.re_le; rw [hre2] at this; exact this
  have h3bo : s.g.bo + 1 ≤ g3.bo := by have := sw.bo_le; rw [hbo2] at this; exact this
  -- the merge with the sure need
  obtain ⟨wn, la, lb, hla, hlb, hlo3⟩ := loOf_parts hlo
  have hlx : laxIn false l = true := by rw [laxIn_ord, hlord, hlo3]; exact laxOrd_laxIn wn la lb
  have hndsl : (flattenNeed laz.sure.ned ++ flattenNeed l).Nodup :=
    List.nodup_append.2 ⟨hsnd, hlnd, fun a ha b hb hab => by
      have h1 := hG.regs a (hsnreg a ha)
      have h2 := (hlreg b hb).1
      omega⟩
  have hltsl : ∀ x ∈ flattenNeed laz.sure.ned ++ flattenNeed l, x < g3.re := by
    intro x hx
    rcases List.mem_append.1 hx with hx | hx
    · have := hG.regs x (hsnreg x hx); omega
    · have := (hlreg x hx).2; omega
  obtain ⟨K', hK', C⟩ := copyNeed_sem laz.sure.ned l [] g3 g4 ned K hc (pairOK_of_noPNN _ _ hlnorm) hlaxs hlx
    hndsl hltsl
  rw [List.append_nil] at hK'
  subst hK'
  have h4re := C.re_le
  have hU4 : unpM g4 = unpM g3 := by rw [C.rest]; rfl
  have hc4 : g4.cond = g3.cond := by rw [C.rest]
  have hbo4 : g4.bo = g3.bo := by rw [C.rest]
  have ht4 : g4.tags = g3.tags := by rw [C.rest]
  have ok4 : GOK g4 := by rw [C.rest]; exact ok3.re _ C.re_le
  have hcn : ∀ x, (x ∈ flattenNeed laz.sure.ned ∨ x ∈ flattenNeed l ∨ (g3.re ≤ x ∧ x < g4.re)) →
      x < g4.re ∧ HoonMap.get g4.cond x = none := by
    intro x hx
    rw [hc4]
    rcases hx with h1 | h1 | h1
    · have := hG.regs x (hsnreg x h1)
      refine ⟨by omega, ?_⟩
      rw [sw.cond_old x (by rw [hre2]; omega), hc2]; exact hG.ncond x (hsnreg x h1)
    · have := hlreg x h1
      refine ⟨by omega, ?_⟩
      rw [sw.cond_old x (by rw [hre2]; exact this.2), hc2]; exact cond_none_of_ge hok this.1
    · exact ⟨h1.2, ok3.cond_none h1.1⟩
  have ND2 : ∀ y, NoDef s y → NoDef s2 y := fun y h => by
    rw [hs2]
    exact (h.same (s' := ⟨g1, s.soft, s.sofp⟩) (by rw [hg1]) (by rw [hg1]) rfl).emit _ (by simp [Opt.blockDefs])
  have ND3 : ∀ y, y < g1.re → (∀ e ∈ laz.ents, y ∉ flattenNeed e.sure.ned) → NoDef s2 y →
      NoDef (⟨g3, s.soft, s.sofp⟩ : GenSf TM) y := fun y hy hn h =>
    DefsG.defs (s := s2) (s' := ⟨g3, s.soft, s.sofp⟩) DW (by rw [hs2]; rfl) y (by rw [hre2]; exact hy)
      (fun ⟨e, he, hm⟩ => hn e he hm) h
  -- the moves in the hop block
  obtain ⟨sa, hc5, hre5, hbo5, hu5⟩ := step_addOps (Tg := fun _ => False) ha ok4
    (fun p hp x hx => (hcn x (C.kregs p hp x hx)).1)
    (OpsCel.of_noSplit (copyNeed_noSplit _ _ _ _ _ _ _ hc (fun p hp => by cases hp)))
    (fun d hd => by
      obtain ⟨p, hp, hpd⟩ := List.mem_filterMap.1 hd
      exact (hcn d (C.kregs p hp d (aliasDst_mem hpd))).2)
    C.dnd
    (fun d hd o b hb => by
      have hb3 : HoonMap.get g3.blocks o = some b := by rw [C.rest] at hb; exact hb
      have hm := List.mem_append.1 (lop_dst C.lop d hd)
      have hcd : HoonMap.get g3.cond d = none := by
        rw [← hc4]; exact (hcn d (hm.elim Or.inl (fun h' => Or.inr (Or.inl h')))).2
      have h2 : NoDef s2 d ∧ (∀ e ∈ laz.ents, d ∉ flattenNeed e.sure.ned) ∧ d < g1.re := by
        rcases hm with h1 | h1
        · exact ⟨ND2 d (hG.once d (hsnreg d h1)), fun e he hm' => hesn e he d hm' h1,
            by have := hG.regs d (hsnreg d h1); omega⟩
        · exact ⟨ND2 d (NoDef.of_ge hok (hlreg d h1).1), fun e he hm' => by
            have := hG.regs d (hentreg e he d hm'); have := (hlreg d h1).1; omega, (hlreg d h1).2⟩
      exact (ND3 d h2.2.2 h2.2.1 h2.1).fresh1 (s := ⟨g3, s.soft, s.sofp⟩) hcd o b hb3)
  have hKfix : K.map (renPole (unproxy g4.cond)) = K :=
    (List.map_congr_left (g := id) fun p hp => renPole_id _ p fun y hy =>
      unproxy_fix (hcn y (C.kregs p hp y hy)).2).trans (List.map_id _)
  rw [hKfix] at hu5
  have ok5 : GOK g' := sa.ok ok4
  -- the state stays well formed with its soft calls: no changed block is the block of a bond
  have ok3S : StOK (⟨g3, s.soft, s.sofp⟩ : GenSf TM) := by
    have h3 := sw.okS s2 rfl hok2 (fun x _ ⟨e, he, heq⟩ => by
      rw [← heq]; exact ⟨by rw [hs2]; exact hentso e he, fun o c hc => by
        rw [hs2] at hc
        have hO := hG.own.ent ⟨e.o, e.sure, A 0, whole⟩ (List.mem_map.2 ⟨e, he, rfl⟩) o c hc
        exact ⟨fun e' => hO.2.1 e'.symm, fun e' => hO.1 e'.symm⟩⟩)
    rw [hs2] at h3
    exact h3
  have ok4S : StOK (⟨g4, s.soft, s.sofp⟩ : GenSf TM) := by
    rw [C.rest]; exact StOK_prep ok3S (Prep.re g3 _ C.re_le) (fun _ p hp => by cases hp) (NoPl.nil _)
  have ok5S : StOK (⟨g', s.soft, s.sofp⟩ : GenSf TM) :=
    sa.okS ⟨g4, s.soft, s.sofp⟩ rfl ok4S (fun x _ hx => by rw [hx]; exact Bare.of_ge hok (Nat.le_refl _))
  -- the open code after `+lerf`
  have frB : ∀ x, x ≠ s.g.bo → x < g3.bo → HoonMap.get (unpM g') x = HoonMap.get (unpM g3) x := by
    intro x hx hlt
    rw [sa.frameU ok4 x (by rw [hbo4]; exact hlt) hx, hU4]
  have fr : ∀ x, x < s.g.bo → (¬ ∃ e ∈ laz.ents, e.o = x) →
      HoonMap.get (unpM g') x = HoonMap.get (unpM s.g) x := by
    intro x hx hne
    rw [frB x (Nat.ne_of_lt hx) (by omega), sw.frameU hok2.gok x (by rw [hbo2]; omega) hne, U2,
      if_neg (Nat.ne_of_lt hx)]
  have hbN : HoonMap.get (unpM g') s.g.bo = some ⟨bt0.par, K ++ bt0.body, bt0.fin⟩ := by
    refine hu5 bt0 ?_
    rw [hU4, sw.frameU hok2.gok s.g.bo (by rw [hbo2]; omega) (fun ⟨e, he, heq⟩ => by
      have := hentlt e he; omega), U2, if_pos rfl]
  have frontG : ∀ x b, HoonMap.get (unpM s.g) x = some b → (∀ q ∈ entries (A 0) laz whole, q.o ≠ x) →
      ∃ K, HoonMap.get (unpM g') x = some ⟨b.par, K ++ b.body, b.fin⟩ := fun x b hb hne =>
    front_of_eq (fr x (unpM_lt hok (by rw [hb]; rfl)) (fun ⟨e, he, heq⟩ =>
      hne ⟨e.o, e.sure, A 0, whole⟩ (List.mem_map.2 ⟨e, he, rfl⟩) heq)) hb
  have keepG : ∀ x b, HoonMap.get (unpM s.g) x = some b →
      ∃ b', HoonMap.get (unpM g') x = some b' ∧ b'.par = b.par := by
    intro x b hb
    have hx : x < s.g.bo := unpM_lt hok (by rw [hb]; rfl)
    obtain ⟨b3, hb3, e3⟩ := sw.keepU hok2.gok x b (by rw [U2, if_neg (Nat.ne_of_lt hx)]; exact hb)
    obtain ⟨b5, hb5, e5⟩ := sa.keepU ok4 x b3 (by rw [hU4]; exact hb3)
    exact ⟨b5, hb5, e5.trans e3⟩
  have cr := copyNeed_rel _ _ _ _ _ _ _ hc
  -- (DEFS): the hop block, the walk, the moves
  have ND5 : ∀ y, y ∉ K.filterMap Opt.aliasDst → NoDef (⟨g3, s.soft, s.sofp⟩ : GenSf TM) y →
      NoDef (⟨g', s.soft, s.sofp⟩ : GenSf TM) y := fun y hy h =>
    NoDef.of_raw (s := ⟨g', s.soft, s.sofp⟩)
      (noDB_addOps ha ok4.nodrop
        (fun _ _ hb => (h.same (s' := ⟨g4, s.soft, s.sofp⟩) (by rw [C.rest]) hc4 rfl).blk_raw hb)
        (fun p hp d hd => by
          rw [unproxy_fix (hcn d (C.kregs p hp d (aliasDst_mem hd))).2]
          exact fun e => hy (e ▸ List.mem_filterMap.2 ⟨p, hp, hd⟩)))
      h.pro h.req
  -- (G), (K), run 46: the gates run at the blocks of the entries, the moves go into the new block
  have hE2 : ∀ x, x < s2.g.bo → (∃ e ∈ laz.ents, e.o = x) → CelLab s2 x := fun x _ ⟨e, he, hx⟩ => by
    subst hx; rw [hs2]
    exact ((hG.cel.entC ⟨e.o, e.sure, A 0, whole⟩ (List.mem_map.2 ⟨e, he, rfl⟩)).same
      (s' := ⟨g1, s.soft, s.sofp⟩) (by rw [hg1])).emitS_old (by show e.o < g1.bo; rw [hbo1]; exact hentlt e he) _
  have hK3 : CelKeep s2 (⟨g3, s.soft, s.sofp⟩ : GenSf TM) := sw.celK hok2.gok s2 ⟨g3, s.soft, s.sofp⟩ rfl rfl
  have hN2 : CelLab s2 s.g.bo := by
    have := CelLab.emitS_new (⟨g1, s.soft, s.sofp⟩ : GenSf TM) (b := ⟨[], [], Termin.hop th⟩) opsCel_nil
    rw [hs2, ← hbo1]; exact this
  have hE4 : ∀ x, x < g4.bo → x = s.g.bo → CelLab (⟨g4, s.soft, s.sofp⟩ : GenSf TM) x := fun x _ hx => by
    subst hx; exact (hK3 _ (by rw [hbo2]; omega) hN2).same (by rw [C.rest])
  have hK5 : CelKeep (⟨g4, s.soft, s.sofp⟩ : GenSf TM) (⟨g', s.soft, s.sofp⟩ : GenSf TM) :=
    sa.celK ok4 ⟨g4, s.soft, s.sofp⟩ ⟨g', s.soft, s.sofp⟩ rfl rfl
  have hKeep : CelKeep s (⟨g', s.soft, s.sofp⟩ : GenSf TM) := fun x hx hc =>
    hK5 x (by show x < g4.bo; omega) ((hK3 x (by rw [hbo2]; omega) (by
      rw [hs2]
      exact (hc.same (s' := ⟨g1, s.soft, s.sofp⟩) (by rw [hg1])).emitS_old
        (by show x < g1.bo; rw [hbo1]; exact hx) _)).same (by rw [C.rest]))
  have hPK3 : ParKeep s2 (⟨g3, s.soft, s.sofp⟩ : GenSf TM) := sw.parK hok2.gok s2 ⟨g3, s.soft, s.sofp⟩ rfl rfl
  have hPK5 : ParKeep (⟨g4, s.soft, s.sofp⟩ : GenSf TM) (⟨g', s.soft, s.sofp⟩ : GenSf TM) :=
    sa.parK ok4 ⟨g4, s.soft, s.sofp⟩ ⟨g', s.soft, s.sofp⟩ rfl rfl
  have hPKeep : ParKeep s (⟨g', s.soft, s.sofp⟩ : GenSf TM) := fun x hx hc =>
    hPK5 x (by show x < g4.bo; omega) ((hPK3 x (by rw [hbo2]; omega) (by
      rw [hs2]
      exact (hc.same (s' := ⟨g1, s.soft, s.sofp⟩) (by rw [hg1])).emitS_old
        (by show x < g1.bo; rw [hbo1]; exact hx) _)).same (by rw [C.rest]))
  have hNew : CelLab (⟨g', s.soft, s.sofp⟩ : GenSf TM) s.g.bo :=
    hK5 _ (by show s.g.bo < g4.bo; omega) (hE4 _ (by omega) rfl)
  refine
    { ok := ok5S
      celKeep := hKeep
      parKeep := hPKeep
      cel_o := hNew
      shape := fun hS => by
        have h1 : BlkShape (⟨g1, s.soft, s.sofp⟩ : GenSf TM) := hS.same (by rw [hg1]) hc1
        have h2 : BlkShape s2 := by
          rw [hs2]
          exact h1.emitHop hok1.toLab [] hG.th_args
            (by show th.there < g1.bo; rw [hbo1]; exact unpM_lt hok (by rw [hbt]; rfl))
            (fun b2 hb2 => par_nil_of_unp hG.th_blk b2 (by rw [hg1] at hb2; exact hb2))
            (hG.cel.thC.same (s' := ⟨g1, s.soft, s.sofp⟩) (by rw [hg1]))
        have h3 : BlkShape (⟨g3, s.soft, s.sofp⟩ : GenSf TM) :=
          sw.shp hok2.gok s2 _ rfl rfl (fun h => by rw [hs2]; exact h) (fun _ => hE2) h2
        exact sa.shp ok4 ⟨g4, s.soft, s.sofp⟩ _ rfl rfl (fun h => h) (fun _ => hE4)
          (h3.same (by rw [C.rest]) hc4)
      defs := fun y hy hn h => ND5 y (fun hm => by
          obtain ⟨p, hp, hd⟩ := List.mem_filterMap.1 hm
          rcases List.mem_append.1 ((C.lop p hp).dst hd) with h1 | h1
          · exact hn (hsnreg y h1)
          · have := (hlreg y h1).1; omega)
        (ND3 y (by omega) (fun e he hm => hn (hentreg e he y hm)) (ND2 y h))
      once := fun x hx => ND5 x (C.ndst x hx) (by
        rcases C.regs x hx with h1 | h1 | h1
        · exact ND3 x (by have := hG.regs x (hsnreg x h1); omega) (fun e he hm => hesn e he x hm h1)
            (ND2 x (hG.once x (hsnreg x h1)))
        · exact ND3 x (hlreg x h1).2 (fun e he hm => by
            have := hG.regs x (hentreg e he x hm); have := (hlreg x h1).1; omega)
            (ND2 x (NoDef.of_ge hok (hlreg x h1).1))
        · exact NoDef.of_ge ok3S h1.1)
      fam := by
        have e3 : (⟨g3, s2.soft, s2.sofp⟩ : GenSf TM) = ⟨g3, s.soft, s.sofp⟩ := by rw [hs2]; rfl
        exact lerf_famP (s3 := ⟨g3, s.soft, s.sofp⟩) (s' := ⟨g', s.soft, s.sofp⟩) hok (by rw [hs2]; rfl)
          (by rw [hs2]; rfl) hc2 (by rw [hre2]; exact hre1) U2
          (fun x hx => by
            rw [hbt0] at hx
            simp [renBlob, renFin, renJmp, Opt.finRegs, Opt.jmpRegs, hG.th_args] at hx)
          hp0
          (fun y hy => by rw [hre2]; exact hlreg y hy) (fun y hy => hG.regs y (hsnreg y hy))
          (fun h2 hl2 hGF2 _ => by
            obtain ⟨a, b, _⟩ := FamHome.atLerfWalk laz.ents s2 g3 h2 hok2 hw wpre
              (fun e he o' c hc => Own.noHome (hG.own.ent ⟨e.o, e.sure, A 0, whole⟩ (List.mem_map.2 ⟨e, he, rfl⟩))
                (hentso e he) o' c (by rw [hs2] at hc; exact hc))
              hl2 (fun e he y hy => hGF2 y (Or.inr ⟨e, he, by rw [hs2]; exact hns e he, hy⟩))
            rw [e3] at a b
            exact ⟨a, b⟩)
          ok3S sw.re_le rfl ok5S rfl (hc5.trans hc4) (hbo5.trans hbo4)
          (by
            rw [sw.frameU hok2.gok s.g.bo (by rw [hbo2]; omega) (fun ⟨e, he, heq⟩ => by
              have := hentlt e he; omega), U2, if_pos rfl])
          hbN frB (fun p hp x hx => (C.kregs p hp x hx).imp id (Or.imp id (·.1)))
          (fun x hx => (C.regs x hx).imp id (Or.imp id (·.1)))
      names := by
        have e3 : (⟨g3, s2.soft, s2.sofp⟩ : GenSf TM) = ⟨g3, s.soft, s.sofp⟩ := by rw [hs2]; rfl
        exact lerf_names (s3 := ⟨g3, s.soft, s.sofp⟩) (s' := ⟨g', s.soft, s.sofp⟩) hok (by rw [hs2]; rfl) hc2
          (by rw [hre2]; exact hre1) (by rw [hbo2]; omega) U2
          (fun x hx => by
            rw [hbt0] at hx
            simp [renBlob, renFin, renJmp, Opt.finRegs, Opt.jmpRegs, hG.th_args] at hx)
          (fun y hy => by rw [hre2]; exact hlreg y hy)
          (fun ep x hx hxl hxz hep hne hq => by
            have a := Quiet.atLerfWalk hxl laz.ents s2 g3 hok2 hw wpre
              (fun e he o' c hc => Own.noHome (hG.own.ent ⟨e.o, e.sure, A 0, whole⟩ (List.mem_map.2 ⟨e, he, rfl⟩))
                (hentso e he) o' c (by rw [hs2] at hc; exact hc))
              hx (fun e he hm => hxz (mem_lazyRegs.2 (Or.inr
                ⟨⟨e.o, e.sure, A 0, whole⟩, List.mem_map.2 ⟨e, he, rfl⟩, hm⟩))) hep hne hq
            rw [e3] at a
            exact a)
          ok3S sw.re_le ok5S rfl (hc5.trans hc4) (hbo5.trans hbo4)
          (by
            rw [sw.frameU hok2.gok s.g.bo (by rw [hbo2]; omega) (fun ⟨e, he, heq⟩ => by
              have := hentlt e he; omega), U2, if_pos rfl])
          hbN frB (fun p hp x hx => (C.kregs p hp x hx).imp id (Or.imp id (·.1)))
      soft := rfl
      sofp_old := fun _ _ => rfl
      sofp_sub := fun _ _ h => h
      sofp_in := fun q hq => by
        obtain ⟨e, he, rfl⟩ := List.mem_map.1 hq
        exact hns e he
      breg := fun j c hc b b' hb hb' => by
        have hb2 : HoonMap.get (unpM g') j = some b' := hb'
        rw [fr j (hok.key_lt hc) (fun ⟨e, he, heq⟩ => by
          rcases hG.ent ⟨e.o, e.sure, A 0, whole⟩ (List.mem_map.2 ⟨e, he, rfl⟩) with ⟨_, h⟩ | h
          · have h' : HoonMap.get s.soft e.o = none := h
            rw [heq, hc] at h'; cases h'
          · rw [show HoonMap.get s.sofp e.o = none from hns e he] at h; cases h), hb] at hb2
        cases hb2
        exact ⟨[], rfl, fun p hp => by cases hp⟩
      th_eq := by show jmp0 g1.bo = jmp0 s.g.bo; rw [hbo1]
      ents := rfl
      lok := rfl
      bo_lt := by show s.g.bo < g'.bo; omega
      re_le := by show s.g.re ≤ g'.re; omega
      tags := fun x hx => by
        show HoonMap.get g'.tags x = _
        rw [sa.tags x (by omega), ht4, sw.tags x (by rw [hbo2]; omega), ht2]
      frame := fun x hx hq _ => fr x hx (fun ⟨e, he, heq⟩ =>
        hq ⟨e.o, e.sure, A 0, whole⟩ (List.mem_map.2 ⟨e, he, rfl⟩) heq)
      keep := keepG
      front := frontG
      blk := ⟨_, hbN, hp0⟩
      regs := fun x hx => by
        show (s.g.re ≤ x ∨ x ∈ flattenNeed laz.sure.ned) ∧ x < g'.re
        rcases C.regs x hx with h1 | h1 | h1
        · have := hG.regs x (hsnreg x h1); exact ⟨Or.inr h1, by omega⟩
        · have := hlreg x h1; exact ⟨Or.inl this.1, by omega⟩
        · exact ⟨Or.inl (by omega), by omega⟩
      nodup := C.nodup
      ncond := fun x hx => by
        show HoonMap.get g'.cond x = none
        rw [hc5]; exact (hcn x (C.regs x hx)).2
      cond := fun k e hk => by
        have hk' : HoonMap.get g3.cond k = some e := by rw [← hc4, ← hc5]; exact hk
        rcases sw.cond_new k e hk' with h1 | ⟨a, _, _, e', he', htag⟩
        · exact Or.inl (by rw [← hc2]; exact h1)
        · refine Or.inr ⟨by rw [hre2] at a; omega, ⟨e'.o, e'.sure, A 0, whole⟩, List.mem_map.2 ⟨e', he', rfl⟩,
            Or.inl ?_⟩
          rw [← ht2]; exact htag
      cond_old := fun k hk => by
        show HoonMap.get g'.cond k = _
        rw [hc5, hc4, sw.cond_old k (by rw [hre2]; omega), hc2]
      lax := cr.laxIn false hlaxs hlx
      norm := (cr.norm hnorm hlnorm).1
      normB := cr.normB hnorm hlnorm hnormB (alloc_noBNN lo s.g g1 l hal)
      jumps := fun t ht hn hj => by
        have h1 : NoJmp (⟨g1, s.soft, s.sofp⟩ : GenSf TM) t := hj.same (by rw [hg1]) rfl
        have h2 : NoJmp s2 t := by rw [hs2]; exact h1.emit _ (by simp [finTargets]; exact hn)
        have h3 : NoJmp (⟨g3, s.soft, s.sofp⟩ : GenSf TM) t := by
          have := sw.noJmp (so := s2.soft) (sp := s2.sofp) (sp' := s.sofp) (t := t) (by rw [hbo2]; omega) h2
          rw [hs2] at this; exact this
        have h4 : NoJmp (⟨g4, s.soft, s.sofp⟩ : GenSf TM) t := h3.same (by rw [C.rest]) rfl
        exact sa.noJmp (by rw [hbo4]; omega) h4
      edges := by
        have e1 : EJ s.g.bo s (⟨g1, s.soft, s.sofp⟩ : GenSf TM) (fun t => t = th.there) :=
          EJ.same hok.elt _ (by rw [hg1]) rfl
        have e2 : EJ g1.bo (⟨g1, s.soft, s.sofp⟩ : GenSf TM) s2 (fun t => t = th.there) := by
          rw [hs2]
          exact EJ.emit hok1 _ (fun t ht => by simp [finTargets] at ht; exact Or.inr ht)
        have e3 : EJ s2.g.bo s2 (⟨g3, s.soft, s.sofp⟩ : GenSf TM) (fun _ => False) :=
          sw.ej (s := s2) (s' := ⟨g3, s.soft, s.sofp⟩) hok2 (by rw [hs2]; rfl) _
        have e4 : EJ g3.bo (⟨g3, s.soft, s.sofp⟩ : GenSf TM) ⟨g4, s.soft, s.sofp⟩ (fun _ => False) :=
          EJ.same ok3S.elt _ (by rw [C.rest]) rfl
        have e5 : EJ g4.bo (⟨g4, s.soft, s.sofp⟩ : GenSf TM) ⟨g', s.soft, s.sofp⟩ (fun _ => False) :=
          sa.ej (s := ⟨g4, s.soft, s.sofp⟩) (s' := ⟨g', s.soft, s.sofp⟩) ok4S rfl _
        exact (((e1.trans e2 (Nat.le_of_eq hbo1.symm) (fun t h => Or.inl ⟨by rw [h]; exact ht, h⟩)).trans e3
          (by rw [hbo2]; omega) (fun _ hf => hf.elim)).trans e4 (by omega) (fun _ hf => hf.elim)).trans e5
          (by rw [hbo4]; omega) (fun _ hf => hf.elim)
      nojmp := by
        have h1 : NoJmp (⟨g1, s.soft, s.sofp⟩ : GenSf TM) s.g.bo := NoJmp.of_ge hok1 (Nat.le_of_eq hbo1)
        have h2 : NoJmp s2 s.g.bo := by rw [hs2]; exact h1.emit _ (by simp [finTargets]; omega)
        have h3 : NoJmp (⟨g3, s.soft, s.sofp⟩ : GenSf TM) s.g.bo := by
          have := sw.noJmp (so := s2.soft) (sp := s2.sofp) (sp' := s.sofp) (t := s.g.bo) (by rw [hbo2]; omega) h2
          rw [hs2] at this; exact this
        have h4 : NoJmp (⟨g4, s.soft, s.sofp⟩ : GenSf TM) s.g.bo := h3.same (by rw [C.rest]) rfl
        exact sa.noJmp (by rw [hbo4]; omega) h4
      run := ?_ }
  intro σ w v f rs hW hN hRA _ hparts
  -- the one need holds the noun
  have hfit : fits l v = true := by rw [fits_ord, hlord]; exact hparts
  obtain ⟨cf, hcf⟩ : ∃ cf, cf = copyForm f ned K v := ⟨_, rfl⟩
  have hsome := fillNeed_isSome cf l v (HoonMap.empty : Regs)
  rw [hfit] at hsome
  obtain ⟨ml, hml⟩ := Option.isSome_iff_exists.1 hsome
  have hholds : Holds l v ml := holds_fill cf l v _ ml hml hlnd
  obtain ⟨F, hF⟩ := SW v ml hholds
  refine ⟨glueF F laz.ents cf, ?_⟩
  obtain ⟨f', hf'⟩ : ∃ f', f' = glueF F laz.ents cf := ⟨_, rfl⟩
  rw [← hf']
  have hf'sn : ∀ y ∈ flattenNeed laz.sure.ned, f'.isWhole y = cf.isWhole y ∧ f'.rest y = cf.rest y :=
    fun y hy => by rw [hf']; exact glueF_out F cf y laz.ents (fun e he hin => hesn e he y hin hy)
  have hf'e : ∀ e ∈ laz.ents, ∀ y ∈ flattenNeed e.sure.ned,
      f'.isWhole y = (F e.o).isWhole y ∧ f'.rest y = (F e.o).rest y :=
    fun e he y hy => by rw [hf']; exact glueF_in F cf y laz.ents hepw e he hy
  -- the reference side from the hop block
  have bF : ∀ q ∈ w.frames, q.o < s.g.bo := fun q hq => (hW.frames q hq).1
  have hRA' : RidersApart ((laz, v, f') :: rs) :=
    (ridersApart_iff ((laz, v, f') :: rs)).2 ((ridersApart_iff ((laz, A 0, whole) :: rs)).1 hRA)
  have hE : ∀ q ∈ ridersE ((laz, v, f') :: rs), q.o < s.g.bo := by
    intro q hq
    rw [ridersE_cons] at hq
    rcases List.mem_append.1 hq with h | h
    · obtain ⟨q', hq', ho, _⟩ := entries_o h
      rw [← ho]; exact (hG.ent q' hq').lt hok
    · exact hN.ridersE_lt hok q h
  show RunS (gul := gul) w ⟨g', s.soft, s.sofp⟩ (jmp0 s.g.bo)
    (riders s.g.bo (((⟨⟨ned, laz.sure.lok⟩, []⟩ : Lazy LS), v, f) :: rs)) = _
  rw [← hop_law hok th hG.th_args ⟨bt, hbt, hpar⟩ w _ hRA' hE bF, riders_cons, riders_cons]
  rw [RunS_eq, RunS_eq]
  congr 1
  symm
  show runSoft w.O (unpM (emitS s ⟨[], [], Termin.hop th⟩).g)
      (softX w.O gul (emitS s ⟨[], [], Termin.hop th⟩)
        ((about v s.g.bo laz f' ++ riders s.g.bo rs) ++ w.frames))
      ((about v s.g.bo laz f' ++ riders s.g.bo rs) ++ w.frames) gul w.st w.store w.trace (jmp0 s.g.bo) =
    runSoft w.O (unpM g')
      (softX w.O gul (⟨g', s.soft, s.sofp⟩ : GenSf TM)
        ((about v s.g.bo (⟨⟨ned, laz.sure.lok⟩, []⟩ : Lazy LS) f ++ riders s.g.bo rs) ++ w.frames))
      ((about v s.g.bo (⟨⟨ned, laz.sure.lok⟩, []⟩ : Lazy LS) f ++ riders s.g.bo rs) ++ w.frames) gul w.st
      w.store w.trace (jmp0 s.g.bo)
  -- the hooks: nothing at the new block, the same at the block of a bond
  have n1 : HoonMap.get s.sofp s.g.bo = none := hok.sofp_none (Nat.le_refl _)
  have hso0 : HoonMap.get s.soft s.g.bo = none := hok.soft_none (Nat.le_refl _)
  have inR : ∀ {x : Nat}, HoonMap.get s.soft x = none →
      (softX w.O gul (emitS s ⟨[], [], Termin.hop th⟩)
        ((about v s.g.bo laz f' ++ riders s.g.bo rs) ++ w.frames)).Inert x :=
    fun h => softX_inert (s := emitS s ⟨[], [], Termin.hop th⟩) h
  have inL : ∀ {x : Nat}, HoonMap.get s.soft x = none →
      (softX w.O gul (⟨g', s.soft, s.sofp⟩ : GenSf TM)
        ((about v s.g.bo (⟨⟨ned, laz.sure.lok⟩, []⟩ : Lazy LS) f ++ riders s.g.bo rs) ++ w.frames)).Inert x :=
    fun h => softX_inert (s := (⟨g', s.soft, s.sofp⟩ : GenSf TM)) h
  have hlabL : labs s ((about v s.g.bo (⟨⟨ned, laz.sure.lok⟩, []⟩ : Lazy LS) f ++ riders s.g.bo rs) ++ w.frames) =
      labs s (riders s.g.bo rs) ++ labs s w.frames := by
    rw [labs_append, labs_append, labs_about n1]; rfl
  have hlabR : labs s ((about v s.g.bo laz f' ++ riders s.g.bo rs) ++ w.frames) =
      labs s (riders s.g.bo rs) ++ labs s w.frames := by
    rw [labs_append, labs_append, labs_about n1, labs_nil_of (fun q hq => hns.entries hq), List.nil_append]
  have UR : ∀ x, HoonMap.get (unpM (emitS s ⟨[], [], Termin.hop th⟩).g) x =
      if x = s.g.bo then some bt0 else HoonMap.get (unpM s.g) x := by
    intro x; rw [hbt0]; exact get_unpM_emitS s _ x
  have hokh : StOK (emitS s ⟨[], [], Termin.hop th⟩) :=
    StOK_emit hok _ (by simp [finTargets]; exact ht) (by simp [Opt.blockDefs])
      (by simp [Opt.finRegs, Opt.jmpRegs, hG.th_args]) (by simp [finTargets]; exact hG.th_soft)
  have hbR : HoonMap.get (unpM (emitS s ⟨[], [], Termin.hop th⟩).g) s.g.bo = some bt0 := by
    rw [UR, if_pos rfl]
  have hregR : RegsBelow s.g.re bt0 := unpM_regs hokh hbR
  -- the registers of the riders and of the other frames
  obtain ⟨hRl, _⟩ := List.pairwise_cons.1 hRA
  have outR : ∀ t, ∀ e ∈ riders t rs, ∀ x ∈ flattenNeed e.sur.ned, x < s.g.re ∧ x ∉ lazyRegs laz := by
    intro t e he x hx
    obtain ⟨r, hr, hin⟩ := riders_regs he
    exact ⟨(hN r.1 (List.mem_map.2 ⟨r, hr, rfl⟩)).1 x (hin x hx), fun hl => hRl r hr x hl (hin x hx)⟩
  have outF : ∀ e ∈ w.frames, ∀ x ∈ flattenNeed e.sur.ned, x < s.g.re ∧ x ∉ lazyRegs laz := fun e he x hx =>
    ⟨((hW.frames e he).2 x hx).1, ((hW.frames e he).2 x hx).2 laz (by simp)⟩
  have outM : ∀ (x : Nat), ∀ e ∈ (riders s.g.bo rs).filter (·.o == x) ++ w.frames.filter (·.o == x),
      ∀ y ∈ flattenNeed e.sur.ned, y < s.g.re ∧ y ∉ lazyRegs laz := by
    intro x e he y hy
    rcases List.mem_append.1 he with he | he
    · exact outR s.g.bo e (List.mem_filter.1 he).1 y hy
    · exact outF e (List.mem_filter.1 he).1 y hy
  have outMl : ∀ (x : Nat), ∀ e ∈ (riders s.g.bo rs).filter (·.o == x) ++ w.frames.filter (·.o == x),
      ∀ y ∈ flattenNeed e.sur.ned, y ∉ flattenNeed l := fun x e he y hy hl => by
    have h1 := (outM x e he y hy).1
    have h2 := (hlreg y hl).1
    omega
  have hridle : ∀ q ∈ riders s.g.bo rs, q.o ≤ s.g.bo := by
    intro q hq
    simp only [riders, List.mem_flatMap] at hq
    obtain ⟨r, hr, hq⟩ := hq
    rw [about_eq] at hq
    rcases List.mem_cons.1 hq with rfl | hq
    · exact Nat.le_refl _
    · obtain ⟨q', hq', ho, _⟩ := entries_o hq
      have := (hN r.1 (List.mem_map.2 ⟨r, hr, rfl⟩)).2 q' hq'
      omega
  -- the requests at each block
  have hentne : ∀ q ∈ entries v laz f', q.o ≠ s.g.bo := by
    intro q hq
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 hq
    exact Nat.ne_of_lt (hentlt e he)
  have habout : about v s.g.bo (⟨⟨ned, laz.sure.lok⟩, []⟩ : Lazy LS) f =
      [⟨s.g.bo, ⟨ned, laz.sure.lok⟩, v, f⟩] := rfl
  have fqo : ((about v s.g.bo laz f' ++ riders s.g.bo rs) ++ w.frames).filter (·.o == s.g.bo) =
      ⟨s.g.bo, laz.sure, v, f'⟩ ::
        ((riders s.g.bo rs).filter (·.o == s.g.bo) ++ w.frames.filter (·.o == s.g.bo)) := by
    rw [about_eq, List.cons_append, List.cons_append, filter_cons_eq (⟨s.g.bo, laz.sure, v, f'⟩ : Req)]
    show _ :: List.filter (fun (x : Req) => x.o == s.g.bo) _ = _
    rw [List.filter_append, List.filter_append, filter_o_nil hentne, List.nil_append]
  have fq'o : ((about v s.g.bo (⟨⟨ned, laz.sure.lok⟩, []⟩ : Lazy LS) f ++ riders s.g.bo rs) ++ w.frames).filter
      (·.o == s.g.bo) = ⟨s.g.bo, ⟨ned, laz.sure.lok⟩, v, f⟩ ::
        ((riders s.g.bo rs).filter (·.o == s.g.bo) ++ w.frames.filter (·.o == s.g.bo)) := by
    rw [habout, List.cons_append, List.nil_append, List.cons_append,
      filter_cons_eq (⟨s.g.bo, ⟨ned, laz.sure.lok⟩, v, f⟩ : Req), List.filter_append]
  have fqx : ∀ x, x ≠ s.g.bo → ((about v s.g.bo laz f' ++ riders s.g.bo rs) ++ w.frames).filter (·.o == x) =
      (entries v laz f').filter (·.o == x) ++
        ((riders s.g.bo rs).filter (·.o == x) ++ w.frames.filter (·.o == x)) := by
    intro x hx
    rw [about_eq, List.cons_append, List.cons_append, filter_cons_ne (Ne.symm hx), List.filter_append,
      List.filter_append, List.append_assoc]
  have fq'x : ∀ x, x ≠ s.g.bo →
      ((about v s.g.bo (⟨⟨ned, laz.sure.lok⟩, []⟩ : Lazy LS) f ++ riders s.g.bo rs) ++ w.frames).filter (·.o == x) =
        (riders s.g.bo rs).filter (·.o == x) ++ w.frames.filter (·.o == x) := by
    intro x hx
    rw [habout, List.cons_append, List.nil_append, List.cons_append, filter_cons_ne (Ne.symm hx),
      List.filter_append]
  have hStable : Stable s.g.re (Pin l ml) := by
    intro a a' ha hab y hy
    rw [hab y (hlreg y hy).1]; exact ha y hy
  -- the new code holds the blocks of the walk, and no request is at one of them
  have hExt : Ext s2.g g3 (unpM g')
      (softX w.O gul (⟨g', s.soft, s.sofp⟩ : GenSf TM)
        ((about v s.g.bo (⟨⟨ned, laz.sure.lok⟩, []⟩ : Lazy LS) f ++ riders s.g.bo rs) ++ w.frames))
      ((about v s.g.bo (⟨⟨ned, laz.sure.lok⟩, []⟩ : Lazy LS) f ++ riders s.g.bo rs) ++ w.frames) := by
    intro y hy1 hy2
    rw [hbo2] at hy1
    have hyo : y ≠ s.g.bo := by omega
    refine ⟨frB y hyo hy2, filter_o_nil (fun q hq => ?_), softX_inert (hok.soft_none (by omega))⟩
    rcases List.mem_append.1 hq with hq | hq
    · rcases List.mem_append.1 hq with hq | hq
      · rw [habout] at hq
        rw [List.mem_singleton.1 hq]; exact Ne.symm hyo
      · have := hridle q hq; omega
    · have := bF q hq; omega
  -- the entry of the new block
  have hentry : EntryRel w.O gul s.g.re (Pin l ml) K w.st w.trace
      (fills w.store (⟨s.g.bo, laz.sure, v, f'⟩ ::
        ((riders s.g.bo rs).filter (·.o == s.g.bo) ++ w.frames.filter (·.o == s.g.bo))))
      w.store (⟨s.g.bo, ⟨ned, laz.sure.lok⟩, v, f⟩ ::
        ((riders s.g.bo rs).filter (·.o == s.g.bo) ++ w.frames.filter (·.o == s.g.bo))) := by
    have hap : ∀ q ∈ (riders s.g.bo rs).filter (·.o == s.g.bo) ++ w.frames.filter (·.o == s.g.bo),
        ∀ x ∈ flattenNeed q.sur.ned, x < g3.re ∧ x ∉ flattenNeed laz.sure.ned ∧ x ∉ flattenNeed l := by
      intro q hq x hx
      have := outM s.g.bo q hq x hx
      exact ⟨by omega, fun h => this.2 (hsnreg x h), outMl s.g.bo q hq x hx⟩
    have hce := copy_entry C hndsl hltsl laz.sure.lok (HoonSet.empty : LS) v s.g.bo f _ hap w.O gul w.st
      w.trace w.store w.store (Agree.refl _ _)
    rw [uni_empty, ← hcf] at hce
    have h1 := entryRel_more (N := s.g.re) (N' := g3.re) (by omega)
      (fun y hy => ⟨(hlreg y hy).1, by have := (hlreg y hy).2; omega⟩) hml
      ⟨s.g.bo, ⟨laz.sure.ned, laz.sure.lok⟩, v, cf⟩ _ (outMl s.g.bo) w.O gul K w.st w.trace w.store w.store _
      hce
    have hq : fills w.store (⟨s.g.bo, laz.sure, v, f'⟩ ::
          ((riders s.g.bo rs).filter (·.o == s.g.bo) ++ w.frames.filter (·.o == s.g.bo))) =
        fills w.store (⟨s.g.bo, ⟨laz.sure.ned, laz.sure.lok⟩, v, cf⟩ ::
          ((riders s.g.bo rs).filter (·.o == s.g.bo) ++ w.frames.filter (·.o == s.g.bo))) := by
      rw [fills_cons, fills_cons, fillReq_congr w.store s.g.bo s.g.bo laz.sure v f' cf hf'sn]
      all_goals rfl
    rw [hq]; exact h1
  refine runSoft_step_rel (R := fun a a' => Agree s.g.re a a' ∧ Pin l ml a')
    (J := fun j => j ∈ Opt.getJmps bt0.fin) (j := ⟨[], s.g.bo⟩) (j' := ⟨[], s.g.bo⟩) hbR hbN ?_ ?_
  · rw [stepX_inert (j := ⟨[], s.g.bo⟩) (inR hso0), stepX_inert (j := ⟨[], s.g.bo⟩) (inL hso0),
      blockStep_nopar w.O gul _ hp0, blockStep_nopar w.O gul ⟨bt0.par, K ++ bt0.body, bt0.fin⟩ hp0,
      fqo, fq'o]
    exact blockRest_pre hStable w.O gul bt0 K hregR.body hregR.fin _ _ w.st w.trace w.store w.store hentry
  · intro st1 a a' tr1 j1 hR hJ
    obtain ⟨hj1, hj1a⟩ := hj0 j1 hJ
    refine runSoft_lead (fun j => j.there < s.g.bo ∧ ∀ r ∈ j.args.filterMap id, r < s.g.re)
      (fun a a' => Agree s.g.re a a' ∧ Pin l ml a') ?_ st1 a a' tr1 j1
      ⟨by rw [hj1]; exact ht, by rw [hj1a]; intro r hr; cases hr⟩ hR
    intro j hC st m m' tr hRm
    obtain ⟨hjlt, hjargs⟩ := hC
    have hjo : j.there ≠ s.g.bo := Nat.ne_of_lt hjlt
    cases hbj : HoonMap.get (unpM s.g) j.there with
    | none =>
      have hne : ¬ ∃ e ∈ laz.ents, e.o = j.there := fun ⟨e, he, heq⟩ => by
        rcases hG.ent ⟨e.o, e.sure, A 0, whole⟩ (List.mem_map.2 ⟨e, he, rfl⟩) with ⟨h1, _⟩ | h1
        · have h1' : (HoonMap.get (unpM s.g) e.o).isSome = true := h1
          rw [heq, hbj] at h1'; cases h1'
        · rw [hns e he] at h1; cases h1
      refine Or.inl ⟨?_, ?_⟩
      · rw [UR, if_neg hjo, hbj]; rfl
      · rw [runSoft_eq, fr j.there hjlt hne, hbj]; rfl
    | some b =>
      have hR1 : HoonMap.get (unpM (emitS s ⟨[], [], Termin.hop th⟩).g) j.there = some b := by
        rw [UR, if_neg hjo]; exact hbj
      have hregb : RegsBelow s.g.re b := unpM_regs hok hbj
      obtain ⟨rank, hrank, _⟩ := hok.acyc
      have htl := unpM_targets hok rank hrank hbj
      have hcl : ∀ j' ∈ Opt.getJmps b.fin, j'.there < s.g.bo ∧ ∀ r ∈ j'.args.filterMap id, r < s.g.re :=
        fun j' hj' => ⟨(htl.2 j'.there (by rw [finTargets_getJmps]; exact List.mem_map_of_mem hj')).1,
          fun r hr => hregb.fin r (jmpRegs_finRegs hj' r hr)⟩
      obtain ⟨b', hb', hpar'⟩ := keepG j.there b hbj
      cases hsoj : HoonMap.get s.soft j.there with
      | some ej =>
        -- the block of a bond: it holds no entry, both codes hold it, and the hooks respect the stores
        have hent : ¬ ∃ e ∈ laz.ents, e.o = j.there := fun ⟨e, he, heq⟩ => by
          rw [← heq, hentso e he] at hsoj; cases hsoj
        have hE0 : (entries v laz f').filter (·.o == j.there) = [] := filter_o_nil (fun q hq heq => by
          obtain ⟨e, he, rfl⟩ := List.mem_map.1 hq
          exact hent ⟨e, he, heq⟩)
        have hb'b : b' = b := by
          have h5 := fr j.there hjlt hent
          rw [h5, hbj] at hb'
          exact (Option.some.inj hb').symm
        subst hb'b
        refine lead_hook hStable (fun x => x < s.g.bo) _ j b' hR1 hb' hregb hjargs hcl
          (fun j' h1 h2 => ⟨h1, by rw [h2]; intro r hr; cases hr⟩) ?_ st m m' tr hRm.1 hRm.2 ?_
        · refine hookOK_of (s := emitS s ⟨[], [], Termin.hop th⟩) (s' := (⟨g', s.soft, s.sofp⟩ : GenSf TM)) hokh
            (Nat.le_refl _) hStable (fun x => x < s.g.bo) (fun _ => []) w.O gul (fun _ _ => rfl)
            (fun k hk => by
              show HoonMap.get g'.cond k = HoonMap.get s.g.cond k
              have hk' : k < s.g.re := hk
              rw [hc5, hc4, sw.cond_old k (by rw [hre2]; omega), hc2])
            (fun _ _ _ _ => rfl)
            (fun x e _ _ => by
              show pend (⟨g', s.soft, s.sofp⟩ : GenSf TM) _ x = pend (emitS s ⟨[], [], Termin.hop th⟩) _ x
              rw [pend_sofp (s' := (⟨g', s.soft, s.sofp⟩ : GenSf TM)) (s := s) rfl,
                pend_sofp (s' := emitS s ⟨[], [], Termin.hop th⟩) (s := s) rfl,
                pend_labs, hlabL, pend_labs s ((about v s.g.bo laz f' ++ riders s.g.bo rs) ++ w.frames), hlabR])
            (fun q hq r hr => by
              have hq' : q ∈ labs s ((about v s.g.bo laz f' ++ riders s.g.bo rs) ++ w.frames) := hq
              rw [hlabR] at hq'
              rcases List.mem_append.1 hq' with hq' | hq'
              · exact (outR s.g.bo q (mem_labs hq') r hr).1
              · exact (outF q (mem_labs hq') r hr).1)
            (fun x e _ he hk => hok.soft.out x e he hk) j.there hjlt
        · intro a0 a0' hA hP
          rw [fqx j.there hjo, fq'x j.there hjo, hE0, List.nil_append]
          have hfr := FRel.fills (N := s.g.re)
            ((riders s.g.bo rs).filter (·.o == j.there) ++ w.frames.filter (·.o == j.there)) hA
          unfold EntryRel
          cases e1 : fills a0 ((riders s.g.bo rs).filter (·.o == j.there) ++ w.frames.filter (·.o == j.there)) with
          | none =>
            rw [e1] at hfr
            exact Or.inl (FRel.none_left hfr)
          | some a2 =>
            rw [e1] at hfr
            obtain ⟨a2', e2, hA2⟩ := FRel.some_left hfr
            have hP2 : Pin l ml a2' := fun y hy => by
              rw [fills_get _ a0' a2' e2 y (fun q hq hin => outMl j.there q hq y hin hy)]
              exact hP y hy
            exact ⟨a2', a2', e2, rfl, hA2, hP2⟩
      | none =>
      refine lead_step hStable _ j b b' hR1 hb' hpar' hregb hjargs hcl (inR hsoj) (inL hsoj)
        st m m' tr hRm.1 hRm.2 ?_
      intro a0 a0' hA hP
      rw [fqx j.there hjo, fq'x j.there hjo]
      have hsw : fills a0 ((entries v laz f').filter (·.o == j.there) ++
            ((riders s.g.bo rs).filter (·.o == j.there) ++ w.frames.filter (·.o == j.there))) =
          fills a0 (((riders s.g.bo rs).filter (·.o == j.there) ++ w.frames.filter (·.o == j.there)) ++
            (entries v laz f').filter (·.o == j.there)) :=
        fills_swap _ _ a0 (fun q hq e he y hy hy' =>
          (outM j.there e he y hy').2 (entries_regs (List.mem_filter.1 hq).1 y hy))
      rw [hsw, fills_append]
      have hfr := FRel.fills (N := s.g.re)
        ((riders s.g.bo rs).filter (·.o == j.there) ++ w.frames.filter (·.o == j.there)) hA
      cases e1 : fills a0 ((riders s.g.bo rs).filter (·.o == j.there) ++ w.frames.filter (·.o == j.there)) with
      | none =>
        rw [e1] at hfr
        cases e2 : fills a0' ((riders s.g.bo rs).filter (·.o == j.there) ++ w.frames.filter (·.o == j.there)) with
        | some y => rw [e2] at hfr; exact hfr.elim
        | none => exact Or.inl e2
      | some a2 =>
        rw [e1] at hfr
        obtain ⟨a2', e2, hA2⟩ := FRel.some_left hfr
        have hP2 : Pin l ml a2' := fun y hy => by
          rw [fills_get _ a0' a2' e2 y (fun q hq hin => outMl j.there q hq y hin hy)]
          exact hP y hy
        show LeadRel w.O gul _ _ _ s.g.re (Pin l ml) b' b st tr
          (fills a2 ((entries v laz f').filter (·.o == j.there))) a0' _
        by_cases hent : ∃ e ∈ laz.ents, e.o = j.there
        · -- the block of an entry: the gate's law
          obtain ⟨e, he, heq⟩ := hent
          have hE1 : (entries v laz f').filter (·.o == j.there) = [⟨e.o, e.sure, v, f'⟩] := by
            rw [← heq]; exact ents_filter_one v f' laz.ents hk e he
          rw [hE1]
          have hfe : fills a2 [⟨e.o, e.sure, v, f'⟩] = fillReq a2 ⟨e.o, e.sure, v, F e.o⟩ := by
            rw [fills_cons, fillReq_congr a2 e.o e.o e.sure v f' (F e.o) (hf'e e he)]
            cases fillReq a2 ⟨e.o, e.sure, v, F e.o⟩ <;> rfl
          rw [hfe]
          have hb2 : HoonMap.get (unpM s2.g) e.o = some b := by
            rw [U2, heq, if_neg hjo]; exact hbj
          obtain ⟨b3, hb3, R3⟩ := hF e he b hb2
          have hb'3 : b' = b3 := by
            have h5 := frB j.there hjo (by omega)
            rw [h5, ← heq, hb3] at hb'
            exact (Option.some.inj hb').symm
          subst hb'3
          have R := R3 w.O gul (unpM g') _ _ hExt st tr a2 a2' hA2 hP2
          unfold LeadRel
          cases e3 : fillReq a2 ⟨e.o, e.sure, v, F e.o⟩ with
          | none => rw [e3] at R; exact Or.inr ⟨a2', e2, R⟩
          | some a3 =>
            rw [e3] at R
            obtain ⟨a3', hp, hA3, hP3⟩ := R
            exact ⟨a2', a3', e2, hp, hA3, hP3⟩
        · -- another block: the same content
          have hE0 : (entries v laz f').filter (·.o == j.there) = [] := filter_o_nil (fun q hq heq => by
            obtain ⟨e, he, rfl⟩ := List.mem_map.1 hq
            exact hent ⟨e, he, heq⟩)
          rw [hE0]
          have hb'b : b' = b := by
            have h5 := fr j.there hjlt hent
            rw [h5, hbj] at hb'
            exact (Option.some.inj hb').symm
          subst hb'b
          have hfn : fills a2 [] = some a2 := rfl
          rw [hfn]
          unfold LeadRel
          exact ⟨a2', a2', e2, Path.refl _ _ _ _ _ _ _ _ _, hA2, hP2⟩

end Formalization.SkaModel.RunSpec
