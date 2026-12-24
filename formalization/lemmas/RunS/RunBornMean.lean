import lemmas.RunS.RunBornTail
import lemmas.RunS.RunBlurTrace

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]
variable {blQ : Type} {blT : Formalization.SkaModel.Frame → blQ} {blO : Formalization.SkaModel.Frame → Formalization.SkaModel.Frame} {blG : Formalization.SkaModel.Trace → Prop} [Formalization.SkaModel.RunSpec.BlurAt blT blO blG]

/-! # (BORN-MEAN): the soft call of kind `%mean` is born (SPEC-CASES 6.13; Hoon lines 4329 to 4336)

Track RN1, round of 2026-12-16 (Fable).  The deferred `[%mean p b q body k]` at `mono` `|` whose trap formula is
not `+sound` for the need of the arm:

```
=.  gen  (soft-new prol %mean bell ~ sub-ned [%none ~] 0 there.then.nex-fol2 `[epil body])
(soft-bond nex-arg0 region)
```

`+soft-new` at the prologue block (`[~ ~[[%hmp bell sub-v body]] %hop then.nex-fol2]`) with the kind `%mean`
(2 in the model), then `+soft-bond`: the head, the block of the bond and `last` in front of the prologue block,
and the need of the arm handed back as ONE entry at the main label.  `RunBorn.lean` has the law of these blocks
for a call (kind 0) and `RunBornTail.lean` for a tail call (kind 1).  This file has it for kind 2.

The run from the head, with the entry requested about a noun `x`:

* no try fails: the registers of the need hold the parts of `x`, the prologue block reads them and pushes
  `[%meaf bell parts]`, and the run goes on at `out` (`then.nex-fol2`);
* a try fails: `softJump` at kind 2 pushes `[%mean S]`, `S` the subject that `subjectOf` takes back from the
  pieces, and jumps to `out` past the prologue block.

Either way the run from the head IS the run of the old code from `out` in the trace with ONE mean frame pushed,
on a store that differs from the world's only at the registers of the need (`born_law2`, an exact equation: no
blur).  Two premises, both
facts of the analysis that this track cannot prove:

* (TRAP-CELL) at `x`: `x` is no atom where `+cell-sure` says the sock of the bell knows a cell (there the cut
  has no branch: `softCut_none_sure`);
* the sock of the bell is not `%void` (Hoon line 1939, "by this point the sock of a bell is never %void"; the
  trap's product sock is a cell at line 2700): `+soft-cons` takes `+.k` where the need has nothing.  For a call
  this came from "the subject fits the bell" (`subjectOf_same`); a `%mean` has no such annotation.

Contents: `map_unproxy_none`, `hed_ne_void`, `tel_ne_void`, `subjectOf_some`, `born_run_eq2`, `born_kont2`, `born_law2`.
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

/-- Registers that are no proxies are seen as they are. -/
theorem map_unproxy_none {c : TM (Nat × List Nat)} : ∀ {v : List Nat}, (∀ x ∈ v, HoonMap.get c x = none) →
    v.map (unproxy c) = v
  | [], _ => rfl
  | a :: l, h => by
    rw [List.map_cons, unproxy_fix (h a List.mem_cons_self),
      map_unproxy_none (fun x hx => h x (List.mem_cons_of_mem _ hx))]

/-! ## 1. `+soft-cons` on a sock that is not `%void` -/

theorem hed_ne_void {k : Sock} (h : k ≠ Sock.void) : So.hed k ≠ Sock.void := by
  cases k with
  | void => exact absurd rfl h
  | mk c d => cases c <;> cases d <;> simp [So.hed, Sock.dunno]

theorem tel_ne_void {k : Sock} (h : k ≠ Sock.void) : So.tel k ≠ Sock.void := by
  cases k with
  | void => exact absurd rfl h
  | mk c d => cases c <;> cases d <;> simp [So.tel, Sock.dunno]

/-- `+knit:so` of a sock that is not `%void` behind one with a cape is not `%void`. -/
theorem knit_mk_ne_void (c : Cape) (d : Noun) {k : Sock} (h : k ≠ Sock.void) :
    So.knit (Sock.mk c d) k ≠ Sock.void := by
  cases k with
  | void => exact absurd rfl h
  | mk r d2 =>
    show (if Ca.con c r = Cape.no then Sock.dunno else Sock.mk (Ca.con c r) (C d d2)) ≠ Sock.void
    split <;> simp [Sock.dunno]

/-- **`kno` of `+soft-emit` is not `%void`** when the callee's sock is not. -/
theorem softKno_ne_void {e : SoftCall} (h : e.b.less ≠ Sock.void) : softKno e ≠ Sock.void := by
  unfold Comp.softKno
  split
  · exact knit_mk_ne_void _ _ (tel_ne_void h)
  · exact h

/-- **The subject after the cut is there** (`+soft-cons` as `subjectOf`) when the sock is not `%void`: the
failed tries of the cut are in `tom`, and the registers that receive a noun hold it.  (`subjectOf_same` of
`RunBornCut.lean` without "the noun fits the sock", and without its conclusion about the parts.) -/
theorem subjectOf_some (sur : NeedOrd) (k0 : Sock) (tom : List (Nat × Noun)) (m : Regs) :
    ∀ (ned : Need) (v : Noun) (node : Nat) (k : Sock) (c : Cut), node ≠ 0 →
      softCut sur k0 ned v node 1 = some c → noLax ned = true → k ≠ Sock.void →
      (∀ t ∈ c.tries, (t.1, t.2.1) ∈ tom) → (∀ o ∈ c.own, HoonMap.get m o.1 = some (some o.2)) →
      ∃ S, subjectOf tom m ned node k = some S := by
  intro ned
  induction ned with
  | none =>
    intro v node k c _ _ _ hk _ _
    unfold subjectOf
    cases hl : tom.lookup node with
    | some u => exact ⟨u, rfl⟩
    | none =>
      cases k with
      | void => exact absurd rfl hk
      | mk cp d => exact ⟨d, rfl⟩
  | lax g r h t _ _ => intro _ _ _ _ _ _ hnl; exact absurd hnl (by simp [noLax])
  | this r =>
    intro v node k c _ hc _ _ _ hown
    simp only [softCut, Option.some.injEq] at hc
    subst hc
    unfold subjectOf
    cases hl : tom.lookup node with
    | some u => exact ⟨u, rfl⟩
    | none =>
      have hg := hown (r, v) (List.mem_singleton_self _)
      refine ⟨v, ?_⟩
      show read r m = some v
      unfold read
      rw [hg]
  | pair h t ih1 ih2 =>
    intro v node k c hn hc hnl hk htr hown
    have hnl' : noLax h = true ∧ noLax t = true := by simpa [noLax] using hnl
    cases v with
    | atom n =>
      unfold softCut at hc
      split at hc
      · simp only [Option.some.injEq] at hc; subst hc
        have hm := htr _ (List.mem_singleton_self _)
        have hl := lookup_ne_none tom node _ hm
        unfold subjectOf
        cases hl' : tom.lookup node with
        | none => exact (hl hl').elim
        | some u => exact ⟨u, rfl⟩
      · cases hc
    | cell a b =>
      unfold softCut at hc
      simp only [softHalves_one hn] at hc
      cases hx : softCut sur k0 h a (2 * node) 1 with
      | none => rw [hx] at hc; cases hc
      | some x =>
        cases hy : softCut sur k0 t b (2 * node + 1) 1 with
        | none => rw [hx, hy] at hc; cases hc
        | some y =>
          rw [hx, hy] at hc
          simp only [Option.bind_some, Option.map_some, Option.some.injEq] at hc
          subst hc
          unfold subjectOf
          cases hl : tom.lookup node with
          | some u => exact ⟨u, rfl⟩
          | none =>
            simp only
            obtain ⟨Sa, ea⟩ := ih1 a (2 * node) (So.hed k) x (by omega) hx hnl'.1
              (hed_ne_void hk) (fun t' ht' => htr t' (List.mem_append_left _ ht'))
              (fun o ho => hown o (List.mem_append_left _ ho))
            obtain ⟨Sb, eb⟩ := ih2 b (2 * node + 1) (So.tel k) y (by omega) hy hnl'.2
              (tel_ne_void hk) (fun t' ht' => htr t' (List.mem_append_right _ ht'))
              (fun o ho => hown o (List.mem_append_right _ ho))
            have e2 : Hoon.pegF node 2 = 2 * node := by rw [Hoon.pegF]; simp; omega
            have e3 : Hoon.pegF node 3 = 2 * node + 1 := by rw [Hoon.pegF]; simp; omega
            rw [e2, e3, ea, eb]
            exact ⟨Noun.cell Sa Sb, rfl⟩
  | both r h t ih1 ih2 =>
    intro v node k c hn hc hnl hk htr hown
    cases v with
    | atom n =>
      unfold softCut at hc
      split at hc
      · simp only [Option.some.injEq] at hc; subst hc
        have hm := htr _ (List.mem_singleton_self _)
        have hl := lookup_ne_none tom node _ hm
        unfold subjectOf
        cases hl' : tom.lookup node with
        | none => exact (hl hl').elim
        | some u => exact ⟨u, rfl⟩
      · cases hc
    | cell a b =>
      unfold softCut at hc
      simp only [softHalves_one hn] at hc
      cases hx : softCut sur k0 h a (2 * node) 1 with
      | none => rw [hx] at hc; cases hc
      | some x =>
        cases hy : softCut sur k0 t b (2 * node + 1) 1 with
        | none => rw [hx, hy] at hc; cases hc
        | some y =>
          rw [hx, hy] at hc
          simp only [Option.bind_some, Option.map_some, Option.some.injEq] at hc
          subst hc
          unfold subjectOf
          cases hl : tom.lookup node with
          | some u => exact ⟨u, rfl⟩
          | none =>
            have hg := hown (r, Noun.cell a b) (List.mem_cons_self ..)
            refine ⟨Noun.cell a b, ?_⟩
            show read r m = some (Noun.cell a b)
            unfold read
            rw [hg]

/-! ## 2. The run of the head and the block of the bond, kind 2 -/

section bornRunEq2
variable {s1 : GenSf TM}

set_option maxHeartbeats 1600000 in
/-- **The run from the head of a born deferred `%mean` (kind 2), through the block of the bond**: the requests
at the head (the sure parts of the riders), then the cut of the noun of the entry at the main label.  A rider
that lacks a part, or a cut that fetches a missing cell, is a crash with the trace of the entry.  With no failed
try the run goes on at the prologue block with the store that the cut gives; with one, the subject that
`subjectOf` takes back from the pieces is pushed as the trap, `[%mean S]`, and the run goes on from `out`, past
the prologue (`softJump` at kind 2). -/
theorem born_run_eq2 (hok : StOK s1) (pl : Pole) (out pro : Nat) (bl : Bell) (rin : Option Noun) (subNed : Need)
    (sur : NeedOrd) (aux : Option (Nat × Noun)) (key : Option Noun) (region : List Nat)
    (hnl : noLax subNed = true) (w : World σ) (x : Noun) (fP : Form) (rs : List Rider)
    (hE : ∀ q ∈ ridersE rs, q.o < s1.g.bo) (hF : ∀ q ∈ w.frames, q.o < s1.g.bo)
    {s3 : GenSf TM} (hs3 : s3 = bornS s1 ⟨[], [pl], Termin.hop (jmp0 out)⟩
      (newRec s1.g.bo 2 bl rin subNed sur pro out aux key) region)
    {LL : List Req} (hLL : LL = riders (s1.g.bo + 3) ((softLaz (s1.g.bo + 4) subNed, x, fP) :: rs) ++ w.frames) :
    RunS (gul := gul) w s3 (jmp0 (s1.g.bo + 3)) (riders (s1.g.bo + 3) ((softLaz (s1.g.bo + 4) subNed, x, fP) :: rs)) =
      match fills w.store (ridersS (s1.g.bo + 3) rs) with
      | none => some (Tone.two w.trace)
      | some m1 => match softCut sur bl.less subNed x 1 1 with
        | none => some (Tone.two w.trace)
        | some ct =>
          if ct.tries = [] then
            (runSoft w.O (unpM s3.g) (softX w.O gul s3 LL) LL gul w.st
              (fillTries ct.tries (fillOwn ct.own m1)) w.trace ⟨[], s1.g.bo⟩).map (·.1)
          else
            ((subjectOf (ct.tries.map fun t => (t.1, t.2.1))
                (fillTries ct.tries (fillOwn ct.own m1)) subNed 1
                (So.knit (Sock.mk Cape.yes bl.fol) (So.tel bl.less))).bind fun S =>
              runSoft w.O (unpM s3.g) (softX w.O gul s3 LL) LL gul w.st
                (fillTries ct.tries (fillOwn ct.own m1)) ((Tag.mean, S) :: w.trace)
                (jmp0 out)).map (·.1) := by
  -- the blocks and the hooks of the born state
  have hb3 : HoonMap.get (unpM s3.g) (s1.g.bo + 3) = some ⟨[], [], Termin.hop (jmp0 (s1.g.bo + 2))⟩ := by
    rw [hs3, bornS_unpM, if_pos rfl]; rfl
  have hb2 : HoonMap.get (unpM s3.g) (s1.g.bo + 2) = some ⟨[], [], Termin.hop (jmp0 (s1.g.bo + 1))⟩ := by
    rw [hs3, bornS_unpM, if_neg (by omega), if_pos rfl]; rfl
  have hb1 : HoonMap.get (unpM s3.g) (s1.g.bo + 1) = some ⟨[], [], Termin.hop (jmp0 s1.g.bo)⟩ := by
    rw [hs3, bornS_unpM, if_neg (by omega), if_neg (by omega), if_pos rfl]; rfl
  have hso3 : HoonMap.get s3.soft (s1.g.bo + 3) = none := by
    rw [hs3, bornS_soft, if_neg (by omega), if_neg (by omega)]; exact hok.soft_none (by omega)
  have hso1 : HoonMap.get s3.soft (s1.g.bo + 1) = none := by
    rw [hs3, bornS_soft, if_neg (by omega), if_neg (by omega)]; exact hok.soft_none (by omega)
  have hso2 : HoonMap.get s3.soft (s1.g.bo + 2) =
      some (bornRec (newRec s1.g.bo 2 bl rin subNed sur pro out aux key) s1.g.bo) := by
    rw [hs3, bornS_soft, if_pos rfl]
  -- where the requests are
  have hR : ∀ q ∈ riders (s1.g.bo + 3) rs, q.o = s1.g.bo + 3 ∨ q.o < s1.g.bo := fun q hq => by
    rcases mem_riders hq with h | h
    · exact Or.inl h
    · exact Or.inr (hE q h)
  have hLL' : LL = (⟨s1.g.bo + 3, Sure.bunt, x, fP⟩ : Req) :: (⟨s1.g.bo + 4, ⟨subNed, HoonSet.empty⟩, x, fP⟩ : Req) ::
      (riders (s1.g.bo + 3) rs ++ w.frames) := by
    rw [hLL, riders_cons]; rfl
  have hrest : ∀ q ∈ riders (s1.g.bo + 3) rs ++ w.frames, q.o = s1.g.bo + 3 ∨ q.o < s1.g.bo := fun q hq => by
    rcases List.mem_append.1 hq with hq | hq
    · exact hR q hq
    · exact Or.inr (hF q hq)
  have f3 : LL.filter (·.o == s1.g.bo + 3) = ⟨s1.g.bo + 3, Sure.bunt, x, fP⟩ :: ridersS (s1.g.bo + 3) rs := by
    rw [hLL', List.filter_cons, List.filter_cons, List.filter_append, riders_at_self _ rs
      (fun q hq => by have := hE q hq; omega), filter_o_nil (fun q hq => by have := hF q hq; omega)]
    simp
  have fN : ∀ k, k ≠ s1.g.bo + 3 → k ≠ s1.g.bo + 4 → s1.g.bo ≤ k → LL.filter (·.o == k) = [] := by
    intro k h3 h4 hk
    rw [hLL', List.filter_cons, List.filter_cons, filter_o_nil (fun q hq => by
      rcases hrest q hq with h | h <;> omega)]
    simp only [beq_iff_eq]
    rw [if_neg (by intro e; exact h3 e.symm), if_neg (by intro e; exact h4 e.symm)]
  have fill_bunt : ∀ m, fillReq m (⟨s1.g.bo + 3, Sure.bunt, x, fP⟩ : Req) = some m := fun m => by
    show fillReq m ⟨s1.g.bo + 3, ⟨Need.none, HoonSet.empty⟩, x, fP⟩ = some m
    rw [fillReq_nolook]; rfl
  -- the head
  rw [RunS_eq, ← hLL]
  show (runSoft w.O (unpM s3.g) (softX w.O gul s3 LL) LL gul w.st w.store w.trace ⟨[], s1.g.bo + 3⟩).map _ = _
  rw [runSoft_hookHop (s1.g.bo + 3) _ hb3, f3, fills_cons, fill_bunt, Option.bind_some]
  cases hm1 : fills w.store (ridersS (s1.g.bo + 3) rs) with
  | none => rfl
  | some m1 =>
  simp only [(softX_inert hso3).1, (softX_inert hso3).2, Option.bind_some]
  -- the block of the bond
  rw [show jmp0 (s1.g.bo + 2) = ⟨[], s1.g.bo + 2⟩ from rfl]
  rw [runSoft_hookHop (s1.g.bo + 2) _ hb2, fN _ (by omega) (by omega) (by omega)]
  have hpend : pend s3 LL (s1.g.bo + 2) = some [⟨x, subNed, HoonSet.toList (HoonSet.empty : LS), 1, 1⟩] := by
    rw [hLL', hs3]
    exact pend_born _ _ region hok [_] _ _ rfl (fun q hq => by rw [List.mem_singleton.1 hq]; simp)
      (fun q hq => by rcases hrest q hq with h | h <;> omega) hnl
  have htk : ∀ m, takenAt s3 LL (s1.g.bo + 2) (bornRec (newRec s1.g.bo 2 bl rin subNed sur pro out aux key) s1.g.bo) m =
      some [⟨x, subNed, HoonSet.toList (HoonSet.empty : LS), 1, 1⟩] := fun m => by
    rw [takenAt_eq, hpend]; rfl
  have hcut : cutAll sur bl.less [⟨x, subNed, HoonSet.toList (HoonSet.empty : LS), 1, 1⟩] =
      (softCut sur bl.less subNed x 1 1).map fun c => ⟨c.own ++ [], c.tries ++ []⟩ := by
    rw [cutAll_one]
    unfold cutOne
    rw [if_pos (by rw [List.all_eq_true]; intro a ha; exact absurd ha (HoonSet.mem_empty a))]
  have hfill : (softX w.O gul s3 LL).fill (s1.g.bo + 2) m1 =
      some ((softCut sur bl.less subNed x 1 1).map fun c =>
        fillTries (c.tries ++ []) (fillOwn (c.own ++ []) m1)) := by
    simp only [softX, hso2, softFill, htk, Option.map_some]
    show some ((cutAll sur bl.less _).map _) = _
    rw [hcut, Option.map_map]
    rfl
  rw [show fills m1 ([] : List Req) = some m1 from rfl]
  dsimp only
  rw [hfill, Option.bind_some]
  cases hct : softCut sur bl.less subNed x 1 1 with
  | none => rfl
  | some ct =>
  simp only [Option.map_some, List.append_nil]
  have hjump : ∀ st m tr, (softX w.O gul s3 LL).jump (s1.g.bo + 2) st m tr =
      softJump w.O gul s3 LL (s1.g.bo + 2)
        (bornRec (newRec s1.g.bo 2 bl rin subNed sur pro out aux key) s1.g.bo) st m tr := fun st m tr => by
    simp only [softX, hso2]
  rw [hjump]
  unfold softJump
  rw [htk, Option.bind_some]
  show ((Option.bind (cutAll sur bl.less _) _).bind _).map _ = _
  rw [hcut, hct, Option.map_some, Option.bind_some]
  simp only [List.append_nil, filter_tryFails hct]
  by_cases hnil : ct.tries = []
  · rw [if_pos hnil]
    rw [if_pos (by rw [hnil]; rfl), Option.bind_some]
    rw [show jmp0 (s1.g.bo + 1) = ⟨[], s1.g.bo + 1⟩ from rfl]
    rw [runSoft_hop_block (s1.g.bo + 1) _ hb1 (softX_inert hso1), fN _ (by omega) (by omega) (by omega)]
    rfl
  · rw [if_neg hnil]
    rw [if_neg (by intro e; exact hnil (List.map_eq_nil_iff.1 e))]
    simp only [newRec, bornRec, softKno_mk2]
    cases hS : subjectOf (ct.tries.map fun t => (t.1, t.2.1))
        (fillTries ct.tries (fillOwn ct.own m1)) subNed 1
        (So.knit (Sock.mk Cape.yes bl.fol) (So.tel bl.less)) with
    | none => rfl
    | some S => rfl

end bornRunEq2

/-! ## 3. From `out` on -/

/-- **The store after the bond is the store that the requests at `out` give** to the store that the cut fills
on the world's store: the cut (`F`, which writes the registers of the need of the arm) and the sure parts of
the riders write registers apart.  (`born_kont` of `RunBorn.lean` without the register of a product.) -/
theorem born_kont2 {s1 : GenSf TM} (hok : StOK s1) (out : Nat)
    (hout : ∃ b, HoonMap.get (unpM s1.g) out = some b ∧ b.par = []) (hso : HoonMap.get s1.soft out = none)
    (w : World σ) (rs : List Rider) (hRA' : RidersApart rs)
    (hWf : ∀ q ∈ w.frames, q.o < s1.g.bo ∧
      ∀ r ∈ flattenNeed q.sur.ned, r < s1.g.re ∧ ∀ l ∈ rs.map (·.1), r ∉ lazyRegs l)
    (hN : NeedsOK s1 (rs.map (·.1))) (hH : ∀ r ∈ rs, hasParts r.1.sure r.2.1 = true)
    (subNed : Need) (F : Regs → Regs) (hF : Loc (fun y => y ∈ flattenNeed subNed) F)
    (hdis : ∀ r ∈ rs, ∀ y ∈ lazyRegs r.1, y ∉ flattenNeed subNed)
    (t : Nat) (m1 : Regs) (hm1 : fills w.store (ridersS t rs) = some m1) :
    RunS (gul := gul) { w with store := F m1 } s1 (jmp0 out) (ridersE rs) =
      RunS (gul := gul) { w with store := F w.store } s1 (jmp0 out) (riders out rs) := by
  obtain ⟨bt, hbt, hpt⟩ := hout
  have n2 : HoonMap.get s1.sofp out = none := hok.not_label (by rw [hbt]; rfl)
  have hsome := fills_ridersS_isSome out rs (F w.store) hH
  obtain ⟨R, hR⟩ := Option.isSome_iff_exists.1 hsome
  have hG : ∀ q ∈ ridersS t rs ++ ridersS out rs, ∀ y ∈ flattenNeed q.sur.ned, y ∉ flattenNeed subNed := by
    intro q hq y hy
    rcases List.mem_append.1 hq with hq | hq <;>
    · simp only [ridersS, List.mem_map] at hq
      obtain ⟨r, hr, rfl⟩ := hq
      exact hdis r hr y (mem_lazyRegs.2 (Or.inl hy))
  have gOut : ∀ y, y ∈ flattenNeed subNed → HoonMap.get m1 y = HoonMap.get w.store y := fun y hy =>
    fills_get _ _ _ hm1 y (fun q hq hin => hG q (List.mem_append_left _ hq) y hin hy)
  have gOut' : ∀ y, y ∈ flattenNeed subNed → HoonMap.get R y = HoonMap.get (F w.store) y := fun y hy =>
    fills_get _ _ _ hR y (fun q hq hin => hG q (List.mem_append_right _ hq) y hin hy)
  have hAg : Agree s1.g.re R (F m1) := by
    intro y _
    by_cases hyS : y ∈ flattenNeed subNed
    · rw [gOut' _ hyS]
      exact hF.loc _ _ y (gOut y hyS)
    · rw [hF.out _ y hyS]
      exact fills_loc (ridersS out rs) w.store (F w.store) m1 R
        (by rw [← ridersS_atO out t rs, fills_atO]; exact hm1) hR y (by rw [hF.out _ y hyS])
  have stepA := RunS_agreeW (gul := gul) hok out ⟨bt, hbt, hpt⟩ hso { w with store := F w.store } (F m1)
    (ridersS out rs) [] (ridersE rs)
    (fun q hq => by
      simp only [ridersS, List.mem_map] at hq
      obtain ⟨r, _, rfl⟩ := hq; rfl)
    (fun q hq => by cases hq)
    (by
      show FRel s1.g.re (fills (F w.store) (ridersS out rs)) (some (F m1))
      rw [hR]
      exact hAg)
    (fun e he y hy => by
      rcases List.mem_append.1 he with he | he
      · obtain ⟨r, hr, hreg⟩ := ridersE_regs he
        exact (hN r.1 (List.mem_map.2 ⟨r, hr, rfl⟩)).1 y (hreg y hy)
      · exact ((hWf e he).2 y hy).1)
  rw [show ridersE rs = [] ++ ridersE rs from rfl]
  refine stepA.trans ?_
  refine RunS_reqEq _ _ (riders_split _ rs hRA').symm ?_
  show labs s1 (ridersS out rs ++ ridersE rs) = labs s1 (riders out rs)
  rw [labs_append, labs_ridersS n2, labs_riders n2, List.nil_append]

/-! ## 4. The law (BORN-MEAN) -/

/-- **The content of the mean frame that the born blocks of a deferred `%mean` push** (since 2026-12-23, run
forty-one), about the subject `x` of the arm.  HOT (no try of the cut of `x` fails): the frame
`[%meaf bell parts]` of the prologue block, `parts` the split of `x` by the need of the arm.  COLD (a try fails):
the frame `[%mean S]` of the bond, `S` the subject that `+soft-cons` takes back from the pieces and from the data
of the sock of the bell with the arm's formula at its head (the seventh Hoon round).  Track FIN's `cold_trap`
(`lemmas/Fin/FinMearHead.lean`) reads `S` off: its head is the formula of the bell, and it is `Reb` of `x`. -/
def BornFrame (bl : Bell) (subNed : Need) (sur : NeedOrd) (x : Noun) (fr : Frame) : Prop :=
  (∃ vals, split (needToOrd subNed) x = some vals ∧ fr = (Tag.meaf, C bl.toNoun (listNoun id vals))) ∨
  ∃ (ct : Cut) (m1 : Regs) (S : Noun), softCut sur bl.less subNed x 1 1 = some ct ∧ ct.tries ≠ [] ∧
    subjectOf (ct.tries.map fun t => (t.1, t.2.1)) (fillTries ct.tries (fillOwn ct.own m1)) subNed 1
      (So.knit (Sock.mk Cape.yes bl.fol) (So.tel bl.less)) = some S ∧ fr = (Tag.mean, S)

/-- The frame is a mean frame. -/
theorem BornFrame.blur {bl : Bell} {subNed : Need} {sur : NeedOrd} {x : Noun} {fr : Frame}
    (h : BornFrame bl subNed sur x fr) : blurFrame fr = (Tag.mean, A 0) := by
  rcases h with ⟨vals, -, rfl⟩ | ⟨ct, m1, S, -, -, -, rfl⟩
  · exact blurFrame_meaf _
  · exact blurFrame_mean S

set_option maxHeartbeats 3200000 in
/-- **(BORN-MEAN), the soft call of kind `%mean`**: the run from the head of the born blocks, every rider
having its parts, with the entry at the main label requested about `x`, is the run of the old code from `out`
in the trace with one mean frame pushed (`[%meaf bell parts]` by the prologue block when no try fails,
`[%mean S]` by the bond when one does), on a store `mK` that differs from the world's only at the registers of
the need of the arm.  An exact equation; the content of the frame is said (`BornFrame`, since run forty-one).

Premises: (TRAP-CELL) at `x` (`hcell`: the cut does not fetch a missing cell that the sock of the bell knows),
and the sock of the bell is not `%void` (`hvoid`: `+soft-cons` has what the bell knows where the need has
nothing). -/
theorem born_law2C {s1 : GenSf TM} (hok : StOK s1) (out : Nat)
    (hout : ∃ b, HoonMap.get (unpM s1.g) out = some b ∧ b.par = []) (hso : HoonMap.get s1.soft out = none)
    (bl : Bell) (body : Noun) (subNed : Need)
    (hnlo : ordNoLax (needToOrd subNed) = true) (hnl : noLax subNed = true) (hnd : (flattenNeed subNed).Nodup)
    (hsc : ∀ r ∈ flattenNeed subNed, HoonMap.get s1.g.cond r = none)
    (rin : Option Noun) (sur : NeedOrd) (pro : Nat) (aux : Option (Nat × Noun)) (key : Option Noun)
    (region : List Nat)
    {ex : Nat → Prop}
    (X : CallExtX ex s1 (bornS s1 ⟨[], [Pole.hmp bl (flattenNeed subNed) body], Termin.hop (jmp0 out)⟩
      (newRec s1.g.bo 2 bl rin subNed sur pro out aux key) region) region)
    (w : World σ) (x : Noun) (fP : Form) (rs : List Rider)
    (hW : WOld w s1 (rs.map (·.1))) (hN : NeedsOK s1 (rs.map (·.1))) (hRA' : RidersApart rs)
    (hdis : ∀ r ∈ rs, ∀ y ∈ lazyRegs r.1, y ∉ flattenNeed subNed)
    (hH : ∀ r ∈ rs, hasParts r.1.sure r.2.1 = true)
    (hvoid : bl.less ≠ Sock.void)
    (hcell : ∀ z a, sureAt z sur bl.less = some true → slot? z x = some (Noun.atom a) → False) :
    ∃ (fr : Frame) (mK : Regs), BornFrame bl subNed sur x fr ∧
      (∀ k, k ∉ flattenNeed subNed → HoonMap.get mK k = HoonMap.get w.store k) ∧
      RunS (gul := gul) w (bornS s1 ⟨[], [Pole.hmp bl (flattenNeed subNed) body], Termin.hop (jmp0 out)⟩
          (newRec s1.g.bo 2 bl rin subNed sur pro out aux key) region)
        (jmp0 (s1.g.bo + 3)) (riders (s1.g.bo + 3) ((softLaz (s1.g.bo + 4) subNed, x, fP) :: rs)) =
      RunS (gul := gul) { w with store := mK, trace := fr :: w.trace } s1 (jmp0 out) (riders out rs) := by
  have hE : ∀ q ∈ ridersE rs, q.o < s1.g.bo := hN.ridersE_lt hok
  have hF : ∀ q ∈ w.frames, q.o < s1.g.bo := fun q hq => (hW.frames q hq).1
  have hob : out < s1.g.bo := by obtain ⟨b, hb, _⟩ := hout; exact unpM_lt hok (by rw [hb]; rfl)
  rw [born_run_eq2 hok _ out pro bl rin subNed sur aux key region hnl w x fP rs hE hF rfl rfl]
  obtain ⟨m1, hm1⟩ := Option.isSome_iff_exists.1 (fills_ridersS_isSome (s1.g.bo + 3) rs w.store hH)
  rw [hm1]
  dsimp only
  -- what the run from `out` is, in the trace with the frame `fr`
  have hcont : ∀ (F : Regs → Regs), Loc (fun y => y ∈ flattenNeed subNed) F → ∀ fr : Frame,
      ((runSoft w.O (unpM (bornS s1 ⟨[], [Pole.hmp bl (flattenNeed subNed) body],
            Termin.hop (jmp0 out)⟩ (newRec s1.g.bo 2 bl rin subNed sur pro out aux key) region).g)
        (softX w.O gul (bornS s1 ⟨[], [Pole.hmp bl (flattenNeed subNed) body], Termin.hop (jmp0 out)⟩
          (newRec s1.g.bo 2 bl rin subNed sur pro out aux key) region)
          (riders (s1.g.bo + 3) ((softLaz (s1.g.bo + 4) subNed, x, fP) :: rs) ++ w.frames))
        (riders (s1.g.bo + 3) ((softLaz (s1.g.bo + 4) subNed, x, fP) :: rs) ++ w.frames) gul w.st
        (F m1) (fr :: w.trace) (jmp0 out)).map (·.1)) =
        RunS (gul := gul) { w with store := F w.store, trace := fr :: w.trace } s1 (jmp0 out) (riders out rs) := by
    intro F hFl fr
    rw [born_out hok _ _ region X out hob w x fP subNed rs hE w.st (F m1) (fr :: w.trace)]
    have e := born_kont2 (gul := gul) hok out hout hso { w with trace := fr :: w.trace } rs hRA' hW.frames hN hH
      subNed F hFl hdis (s1.g.bo + 3) m1 hm1
    have e' : RunS (gul := gul) { w with st := w.st, store := F m1, trace := fr :: w.trace } s1 (jmp0 out) (ridersE rs) =
        RunS (gul := gul) { w with store := F w.store, trace := fr :: w.trace } s1 (jmp0 out) (riders out rs) := e
    rw [e']
  have hx1 : slot? 1 x = some x := slot?_one x
  cases hct : softCut sur bl.less subNed x 1 1 with
  | none =>
    obtain ⟨z, a, hz, hza⟩ := softCut_none_sure sur bl.less x subNed x 1 (by omega) hx1 hct
    exact (hcell z a hz hza).elim
  | some ct =>
  dsimp only
  have hFl := cut_loc hct
  by_cases hnil : ct.tries = []
  · rw [if_pos hnil]
    -- no failed try: the noun fits, and the prologue block reads the parts and pushes `[%meaf bell parts]`
    have hfx : fits subNed x = true := softCut_nil_fits sur bl.less subNed x 1 1 ct hct hnil
    obtain ⟨m0, hm0⟩ : ∃ m0, fillNeed whole subNed x HoonMap.empty = some m0 := by
      have := fillNeed_isSome whole subNed x HoonMap.empty
      rw [hfx] at this
      exact Option.isSome_iff_exists.1 this
    obtain ⟨vals, hvals, hrd0⟩ := fill_split whole subNed x HoonMap.empty m0 hnlo hnd hm0
    obtain ⟨ct', hct', _, hget⟩ := softCut_holds (flattenNeed subNed) sur bl.less subNed x 1 1 m0 hnl
      (holds_fill whole subNed x HoonMap.empty m0 hm0 hnd) hnd
    rw [hct] at hct'
    cases hct'
    have hrd : (flattenNeed subNed).mapM (fun y => read y (fillTries ct.tries (fillOwn ct.own m1)))
        = some vals := by
      rw [← hrd0]
      exact mapM_congr_mem (fun y hy => by
        unfold read
        rw [← fillOwnC_all (flattenNeed subNed) ct.own m1 (softCut_regs sur bl.less subNed x 1 1 ct hct).1,
          hget m1 y hy hy])
    have hbc : HoonMap.get (unpM (bornS s1 ⟨[], [Pole.hmp bl (flattenNeed subNed) body], Termin.hop (jmp0 out)⟩
        (newRec s1.g.bo 2 bl rin subNed sur pro out aux key) region).g) s1.g.bo =
        some ⟨[], [Pole.hmp bl (flattenNeed subNed) body], Termin.hop ⟨[], out⟩⟩ := by
      rw [bornS_unpM, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos rfl]
      show some (⟨[], [Pole.hmp bl ((flattenNeed subNed).map (unproxy s1.g.cond)) body],
        Termin.hop ⟨[], out⟩⟩ : Blob) = _
      rw [map_unproxy_none (v := flattenNeed subNed) hsc]
    have hsoc : HoonMap.get (bornS s1 ⟨[], [Pole.hmp bl (flattenNeed subNed) body], Termin.hop (jmp0 out)⟩
        (newRec s1.g.bo 2 bl rin subNed sur pro out aux key) region).soft s1.g.bo = none := by
      rw [bornS_soft, if_neg (by omega), if_pos rfl]
    have hfc : (riders (s1.g.bo + 3) ((softLaz (s1.g.bo + 4) subNed, x, fP) :: rs) ++ w.frames).filter
        (·.o == s1.g.bo) = [] := by
      refine filter_o_nil (fun q hq => ?_)
      rcases List.mem_append.1 hq with hq | hq
      · rw [riders_cons] at hq
        rcases List.mem_append.1 hq with hq | hq
        · simp only [about_eq, List.mem_cons] at hq
          rcases hq with rfl | hq
          · simp
          · simp only [entries, softLaz, List.map_cons, List.map_nil, List.mem_cons, List.mem_nil_iff,
              or_false] at hq
            rw [hq]; simp
        · rcases mem_riders hq with h | h
          · omega
          · have := hE q h; omega
      · have := hF q hq; omega
    have hexec : execPole libT w.O gul w.st (Pole.hmp bl (flattenNeed subNed) body)
        (fillTries ct.tries (fillOwn ct.own m1)) w.trace =
        some (Tone.zero (A 0), fillTries ct.tries (fillOwn ct.own m1),
          (Tag.meaf, C bl.toNoun (listNoun id vals)) :: w.trace, w.st) := by
      have hm2 : List.mapM (fun y => read y (fillTries ct.tries (fillOwn ct.own m1)))
          (flattenNeed subNed) = some vals := hrd
      simp [execPole, localPole, hm2]
    have hst : blockStep w.O gul ⟨[], [Pole.hmp bl (flattenNeed subNed) body], Termin.hop ⟨[], out⟩⟩ []
        w.st (fillTries ct.tries (fillOwn ct.own m1)) w.trace ⟨[], s1.g.bo⟩ =
        some (.inr (w.st, fillTries ct.tries (fillOwn ct.own m1),
          (Tag.meaf, C bl.toNoun (listNoun id vals)) :: w.trace, ⟨[], out⟩)) := by
      simp [blockStep, evalPass, evalPassLoop, runOps, hexec, finStep]
    refine ⟨(Tag.meaf, C bl.toNoun (listNoun id vals)), _, Or.inl ⟨vals, hvals, rfl⟩, fun k hk => hFl.out _ k hk, ?_⟩
    rw [runSoft_eq]
    show Option.map _ ((HoonMap.get _ s1.g.bo).bind _) = _
    rw [hbc, Option.bind_some, stepX_inert (softX_inert hsoc), hfc, hst]
    exact hcont _ hFl (Tag.meaf, C bl.toNoun (listNoun id vals))
  · rw [if_neg hnil]
    -- a failed try: the subject taken back from the pieces is pushed as the trap, `[%mean S]`
    obtain ⟨S, hS⟩ := subjectOf_some sur bl.less (ct.tries.map fun t => (t.1, t.2.1))
      (fillTries ct.tries (fillOwn ct.own m1)) subNed x 1 (So.knit (Sock.mk Cape.yes bl.fol) (So.tel bl.less)) ct (by omega) hct hnl
      (knit_mk_ne_void _ _ (tel_ne_void hvoid)) (fun t ht => List.mem_map.2 ⟨t, ht, rfl⟩)
      (fun o ho => by
        rw [(fillTries_loc ct.tries).out _ o.1 (fun ⟨t, ht, hin⟩ =>
          softCut_own_tries sur bl.less subNed x 1 1 ct hct hnd o ho t ht hin)]
        exact fillOwn_get_mem ct.own m1 o ho (softCut_own_nodup sur bl.less subNed x 1 1 ct hct hnd))
    rw [hS, Option.bind_some]
    exact ⟨(Tag.mean, S), _, Or.inr ⟨ct, m1, S, hct, hnil, hS, rfl⟩, fun k hk => hFl.out _ k hk, hcont _ hFl (Tag.mean, S)⟩

/-- **(BORN-MEAN) up to the content of the frame**: `born_law2C` with the frame only said to be a mean frame. -/
theorem born_law2 {s1 : GenSf TM} (hok : StOK s1) (out : Nat)
    (hout : ∃ b, HoonMap.get (unpM s1.g) out = some b ∧ b.par = []) (hso : HoonMap.get s1.soft out = none)
    (bl : Bell) (body : Noun) (subNed : Need)
    (hnlo : ordNoLax (needToOrd subNed) = true) (hnl : noLax subNed = true) (hnd : (flattenNeed subNed).Nodup)
    (hsc : ∀ r ∈ flattenNeed subNed, HoonMap.get s1.g.cond r = none)
    (rin : Option Noun) (sur : NeedOrd) (pro : Nat) (aux : Option (Nat × Noun)) (key : Option Noun)
    (region : List Nat)
    {ex : Nat → Prop}
    (X : CallExtX ex s1 (bornS s1 ⟨[], [Pole.hmp bl (flattenNeed subNed) body], Termin.hop (jmp0 out)⟩
      (newRec s1.g.bo 2 bl rin subNed sur pro out aux key) region) region)
    (w : World σ) (x : Noun) (fP : Form) (rs : List Rider)
    (hW : WOld w s1 (rs.map (·.1))) (hN : NeedsOK s1 (rs.map (·.1))) (hRA' : RidersApart rs)
    (hdis : ∀ r ∈ rs, ∀ y ∈ lazyRegs r.1, y ∉ flattenNeed subNed)
    (hH : ∀ r ∈ rs, hasParts r.1.sure r.2.1 = true)
    (hvoid : bl.less ≠ Sock.void)
    (hcell : ∀ z a, sureAt z sur bl.less = some true → slot? z x = some (Noun.atom a) → False) :
    ∃ (fr : Frame) (mK : Regs), blurFrame fr = (Tag.mean, A 0) ∧
      (∀ k, k ∉ flattenNeed subNed → HoonMap.get mK k = HoonMap.get w.store k) ∧
      RunS (gul := gul) w (bornS s1 ⟨[], [Pole.hmp bl (flattenNeed subNed) body], Termin.hop (jmp0 out)⟩
          (newRec s1.g.bo 2 bl rin subNed sur pro out aux key) region)
        (jmp0 (s1.g.bo + 3)) (riders (s1.g.bo + 3) ((softLaz (s1.g.bo + 4) subNed, x, fP) :: rs)) =
      RunS (gul := gul) { w with store := mK, trace := fr :: w.trace } s1 (jmp0 out) (riders out rs) := by
  obtain ⟨fr, mK, hfr, hmK, hrun⟩ := born_law2C (gul := gul) hok out hout hso bl body subNed hnlo hnl hnd hsc rin sur pro aux key
    region X w x fP rs hW hN hRA' hdis hH hvoid hcell
  exact ⟨fr, mK, hfr.blur, hmK, hrun⟩

end Formalization.SkaModel.RunSpec

