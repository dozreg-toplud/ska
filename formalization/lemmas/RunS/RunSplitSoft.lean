import lemmas.RunS.RunSoftPerm

/-! # (SPLIT) for a need with entries at soft labels: the walk

Track RN1, round of 2026-12-16 (Fable), SPEC-CASES section 7.15.  `+split` (Hoon line 6499) walks the entries of
the need.  An entry at a block is split at its block (`split_step`); an entry at a soft label is split at the
block of the bond of its call (`softSplit_run`, the entry first among the requests).  The walk chains the two
kinds of steps; a request at a soft label is moved to the front of the list and back by `RunS_perm` ((NODES)).
Executed first: harness H19, rows `sgWalk`, `sgRev`.

1. `SoftReqs.of_labs`, `SoftReqs.append`: tools.
2. `softSplit_st`: the state after `+soft-split` of one entry.
3. `Wst`, `SplW`: the steps of a walk.  `splW_law`: **the law of a walk**.
4. `splitLS_splW`: `+split` of the model is such a walk.  `split_runS`: **(SPLIT), the run line, for a need with
   entries at soft labels**.
-/

set_option maxRecDepth 8000

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.Raw.SectCountCheck
open Formalization.Compiler (TreapMap)
open Lazy

variable {σ : Type}

/-! ## 1. Tools for `SoftReqs` -/

theorem labs_congr {s s' : GenSf TM} {L : List Req}
    (h : ∀ q ∈ L, (HoonMap.get s'.sofp q.o).isSome = (HoonMap.get s.sofp q.o).isSome) : labs s' L = labs s L := by
  unfold labs; exact List.filter_congr h

theorem SoftReqs.nil (s : GenSf TM) : SoftReqs s [] :=
  ⟨List.nodup_nil, List.nodup_nil, fun q hq => (by cases hq), fun q hq => (by cases hq)⟩

/-- The same requests at soft labels, in a later state with the same soft calls. -/
theorem SoftReqs.of_labs {s s' : GenSf TM} {A B : List Req} (h : SoftReqs s A) (hl : labs s' B = labs s A)
    (hre : s.g.re ≤ s'.g.re) (hsp : ∀ q ∈ labs s A, HoonMap.get s'.sofp q.o = HoonMap.get s.sofp q.o)
    (hso : s'.soft = s.soft) : SoftReqs s' B where
  lab := by rw [hl]; exact h.lab
  nodup := by rw [hl]; exact h.nodup
  lt := fun q hq r hr => by rw [hl] at hq; exact Nat.lt_of_lt_of_le (h.lt q hq r hr) hre
  recs := fun q hq p c hp hc => by
    rw [hl] at hq; rw [hsp q hq] at hp; rw [hso] at hc; exact h.recs q hq p c hp hc

theorem SoftReqs.append {s : GenSf TM} {A B : List Req} (hA : SoftReqs s A) (hB : SoftReqs s B)
    (hl : ∀ a ∈ labs s A, ∀ b ∈ labs s B, a.o ≠ b.o)
    (hr : ∀ a ∈ labs s A, ∀ b ∈ labs s B, ∀ r ∈ flattenNeed a.sur.ned, r ∉ flattenNeed b.sur.ned) :
    SoftReqs s (A ++ B) where
  lab := by
    rw [labs_append, List.map_append]
    refine List.nodup_append.2 ⟨hA.lab, hB.lab, fun u hu v hv e => ?_⟩
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hu
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hv
    exact hl a ha b hb e
  nodup := by
    rw [labs_append, regsOf_append]
    refine List.nodup_append.2 ⟨hA.nodup, hB.nodup, fun u hu v hv e => ?_⟩
    obtain ⟨a, ha, hua⟩ := List.mem_flatMap.1 hu
    obtain ⟨b, hb, hvb⟩ := List.mem_flatMap.1 hv
    rw [← e] at hvb
    exact hr a ha b hb u hua hvb
  lt := fun q hq => by
    rw [labs_append] at hq
    rcases List.mem_append.1 hq with h | h
    · exact hA.lt q h
    · exact hB.lt q h
  recs := fun q hq => by
    rw [labs_append] at hq
    rcases List.mem_append.1 hq with h | h
    · exact hA.recs q h
    · exact hB.recs q h

/-! ## 2. The state after `+soft-split` of one entry -/

set_option maxHeartbeats 800000 in
/-- **The state after `+soft-split`** (Hoon line 5356) of the entry `e` at a soft label of the call `p.o`: well
formed, the same soft calls and proxies, every old block with its parameters; the label of the entry is retired
and every other old label is as it was; the pieces are at new labels of the same call, each once; their
registers are those of the entry or new, each named once. -/
theorem softSplit_st {e : LazyEnt LS} {s s' : GenSf TM} {bh bt : List (LazyEnt LS)}
    (h : softSplit e s = some ((bh, bt), s')) (hok : StOK s) (hnl : noLax e.sure.ned = true)
    (hnd : (flattenNeed e.sure.ned).Nodup) (hreg : ∀ r ∈ flattenNeed e.sure.ned, r < s.g.re)
    (hnc : ∀ r ∈ flattenNeed e.sure.ned, HoonMap.get s.g.cond r = none) :
    ∃ p, HoonMap.get s.sofp e.o = some p ∧ StOK s' ∧ s'.soft = s.soft ∧ s'.g.cond = s.g.cond ∧
      s.g.bo ≤ s'.g.bo ∧ s.g.re ≤ s'.g.re ∧
      (∀ x b, HoonMap.get (unpM s.g) x = some b → ∃ b', HoonMap.get (unpM s'.g) x = some b' ∧ b'.par = b.par) ∧
      (∀ l, l < s.g.bo → l ≠ e.o → HoonMap.get s'.sofp l = HoonMap.get s.sofp l) ∧
      (∀ b ∈ bh ++ bt, s.g.bo ≤ b.o ∧ b.o < s'.g.bo ∧ ∃ q, HoonMap.get s'.sofp b.o = some q ∧ q.o = p.o) ∧
      ((bh ++ bt).map (·.o)).Nodup ∧
      ((bh ++ bt).flatMap fun b => flattenNeed b.sure.ned).Nodup ∧
      (∀ b ∈ bh ++ bt, ∀ r ∈ flattenNeed b.sure.ned, r < s'.g.re ∧ (r ∈ flattenNeed e.sure.ned ∨ s.g.re ≤ r)) := by
  obtain ⟨p, sh, st, g1, K, hg, hl, hs, ⟨s3, e3, e4⟩, S, hprep, hnd', hregs, hK, nl1, nl2, hcut⟩ :=
    softSplit_gate h hok.nodrop hnl hnd hreg
  obtain ⟨hok', hsoft, hgg, hle, hgone, hkeep, hnew, hents, hndl⟩ := softSplit_ok hok hg hprep hK e3 e4
    (descend_sub (p.node, p.pre) 0) (descend_sub (p.node, p.pre) 1)
    (descend_apart (p.node, p.pre) (Sub.refl _) (Sub.refl _))
  have hcond : s'.g.cond = s.g.cond := by
    rw [hgg]; show g1.cond = _; rw [hprep.rest]
  have hre : s'.g.re = g1.re := by rw [hgg]
  have hunp1 : unpM s'.g = unpM g1 := by rw [hgg]; rfl
  obtain ⟨n1, n2, n3⟩ := List.nodup_append.1 hnd'
  have hsh : ∀ b ∈ bh, b.sure = sh := by
    intro b hb
    rcases (mkPiece_st e3).2.2.2.2 with ⟨ea, _⟩ | ⟨ea, _, _⟩
    · rw [ea] at hb; cases hb
    · rw [ea] at hb; rw [List.mem_singleton.1 hb]
  have hst : ∀ b ∈ bt, b.sure = st := by
    intro b hb
    rcases (mkPiece_st e4).2.2.2.2 with ⟨ea, _⟩ | ⟨ea, _, _⟩
    · rw [ea] at hb; cases hb
    · rw [ea] at hb; rw [List.mem_singleton.1 hb]
  refine ⟨p, hg, hok', hsoft, hcond, hle, by rw [hre]; exact hprep.re_le, ?_, hkeep,
    fun b hb => by obtain ⟨h1, h2, _, h4⟩ := hents b hb; exact ⟨h1, h2, h4⟩, hndl, ?_, ?_⟩
  · intro x b hb
    have hu := unpM_prep hprep (fun z q hq y hy => by
      by_cases hz : z = p.o
      · rw [if_pos hz] at hq
        rcases S.opRegs q hq y hy with h1 | h1
        · exact hnc y h1
        · rcases (hregs y h1).2 with h2 | h2
          · exact hnc y h2
          · exact cond_none_of_ge hok h2
      · rw [if_neg hz] at hq; cases hq) x
    rw [hunp1, hu, hb]
    exact ⟨_, rfl, rfl⟩
  · rcases (mkPiece_st e3).2.2.2.2 with ⟨ea, _⟩ | ⟨ea, _, _⟩ <;>
      rcases (mkPiece_st e4).2.2.2.2 with ⟨eb, _⟩ | ⟨eb, _, _⟩ <;> rw [ea, eb]
    · exact List.nodup_nil
    · simpa using n2
    · simpa using n1
    · simpa using hnd'
  · intro b hb r hr
    rw [hre]
    rcases List.mem_append.1 hb with hb | hb
    · rw [hsh b hb] at hr; exact hregs r (List.mem_append_left _ hr)
    · rw [hst b hb] at hr; exact hregs r (List.mem_append_right _ hr)

/-! ## 3. The walk -/

/-- One step of the walk of `+split`: at the block or the soft label `o`, the sure need `sur` gives the requests
`hs` of the head and `ts` of the tail, each a block or a label with its sure need. -/
structure Wst where
  o : Nat
  sur : Sure LS
  hs : List (Nat × Sure LS)
  ts : List (Nat × Sure LS)

/-- The requests of the halves at a step. -/
def Wst.news (x y : Noun) (fh ft : Form) (t : Wst) : List Req :=
  t.hs.map (fun b => (⟨b.1, b.2, x, fh⟩ : Req)) ++ t.ts.map (fun b => (⟨b.1, b.2, y, ft⟩ : Req))
/-- The request of the need that is split, in the form that the split leaves. -/
def Wst.old (x y : Noun) (fh ft : Form) (t : Wst) : Req :=
  ⟨t.o, t.sur, Noun.cell x y, splitForm fh ft t.sur.ned⟩
/-- The registers of the need of a step. -/
def Wst.regs (t : Wst) : List Nat := flattenNeed t.sur.ned
/-- The registers of the halves. -/
def Wst.nregs (t : Wst) : List Nat := (t.hs ++ t.ts).flatMap fun b => flattenNeed b.2.ned
/-- The new labels of a step at a soft label. -/
def Wst.labs (s : GenSf TM) (t : Wst) : List Nat :=
  if (HoonMap.get s.sofp t.o).isSome = true then (t.hs ++ t.ts).map (·.1) else []

/-- The states of a walk of `+split` over entries: `+split-sure` at the block of an entry that is no soft label
(a half that asks nothing may be left out), `+soft-split` at an entry at a soft label. -/
inductive SplW : GenSf TM → GenSf TM → List Wst → Prop
  | nil (s : GenSf TM) : SplW s s []
  | blk {s s' : GenSf TM} {gb : Gen TM} {o : Nat} {sur sh st : Sure LS} {hs ts : List (Nat × Sure LS)}
      {T : List Wst} (hn : HoonMap.get s.sofp o = none)
      (step : splitSure sur o s.g = some ((sh, st), gb))
      (hh : hs = [(o, sh)] ∨ (sureEmpty sh = true ∧ hs = []))
      (ht : ts = [(o, st)] ∨ (sureEmpty st = true ∧ ts = []))
      (rest : SplW ⟨gb, s.soft, s.sofp⟩ s' T) : SplW s s' (⟨o, sur, hs, ts⟩ :: T)
  | lab {s s1 s' : GenSf TM} {e : LazyEnt LS} {bh bt : List (LazyEnt LS)} {T : List Wst}
      (hl : (HoonMap.get s.sofp e.o).isSome = true)
      (step : softSplit e s = some ((bh, bt), s1))
      (rest : SplW s1 s' T) : SplW s s' (⟨e.o, e.sure, entKeys bh, entKeys bt⟩ :: T)

theorem regsOf_newsW (x y : Noun) (fh ft : Form) (t : Wst) : regsOf (t.news x y fh ft) = t.nregs := by
  simp [regsOf, Wst.news, Wst.nregs, List.flatMap_append, List.flatMap_map]

theorem mem_newsW {x y : Noun} {fh ft : Form} {t : Wst} {q : Req} (h : q ∈ t.news x y fh ft) :
    ∃ b ∈ t.hs ++ t.ts, q.o = b.1 ∧ q.sur = b.2 := by
  unfold Wst.news at h
  rcases List.mem_append.1 h with h | h
  · obtain ⟨b, hb, rfl⟩ := List.mem_map.1 h
    exact ⟨b, List.mem_append_left _ hb, rfl, rfl⟩
  · obtain ⟨b, hb, rfl⟩ := List.mem_map.1 h
    exact ⟨b, List.mem_append_right _ hb, rfl, rfl⟩

theorem regs_newsW {x y : Noun} {fh ft : Form} {t : Wst} {q : Req} (h : q ∈ t.news x y fh ft) :
    ∀ z ∈ flattenNeed q.sur.ned, z ∈ t.nregs := by
  intro z hz
  rw [← regsOf_newsW x y fh ft t]
  exact List.mem_flatMap.2 ⟨q, h, hz⟩

/-! ## 3b. The law of a walk -/

theorem labs_some {s : GenSf TM} {L : List Req} {q : Req} (h : q ∈ labs s L) :
    (HoonMap.get s.sofp q.o).isSome = true := (List.mem_filter.1 h).2

theorem labs_in {s : GenSf TM} {L : List Req} {q : Req} (h1 : q ∈ L)
    (h2 : (HoonMap.get s.sofp q.o).isSome = true) : q ∈ labs s L := List.mem_filter.2 ⟨h1, h2⟩

theorem isSome_get {α : Type} {o : Option α} (h : o.isSome = true) : ∃ a, o = some a := by
  cases o with
  | none => cases h
  | some a => exact ⟨a, rfl⟩

theorem flatMap_congr_mem {α β : Type} {f g : α → List β} : ∀ {l : List α}, (∀ a ∈ l, f a = g a) →
    l.flatMap f = l.flatMap g
  | [], _ => rfl
  | a :: l, h => by
    rw [List.flatMap_cons, List.flatMap_cons, h a (by simp),
      flatMap_congr_mem (fun b hb => h b (List.mem_cons_of_mem _ hb))]

/-- One request at a soft label. -/
theorem SoftReqs.one {s : GenSf TM} {q : Req} (hnd : (flattenNeed q.sur.ned).Nodup)
    (hlt : ∀ r ∈ flattenNeed q.sur.ned, r < s.g.re)
    (hrec : ∀ p c, HoonMap.get s.sofp q.o = some p → HoonMap.get s.soft p.o = some c →
      ∀ z ∈ c.req, ∀ r ∈ flattenNeed q.sur.ned, r ∉ flattenNeed z.2.1) : SoftReqs s [q] := by
  have hsub : (labs s [q]).Sublist [q] := List.filter_sublist
  refine ⟨(hsub.map _).nodup (by simp), (sublist_regsOf hsub).nodup (by simpa [regsOf] using hnd),
    fun q' hq' => ?_, fun q' hq' => ?_⟩
  · rw [List.mem_singleton.1 (hsub.subset hq')]; exact hlt
  · rw [List.mem_singleton.1 (hsub.subset hq')]; exact hrec

set_option maxHeartbeats 6400000 in
/-- **The law of a walk of `+split`** over entries at blocks and at soft labels.  The state after is well formed,
with the same soft calls and proxies.  The halves name registers of the needs they split or new ones, none
twice.  An old label that is no entry is as it was; a half is at the block of its entry, or at a new label of the
call of its entry, each new label once.  The run of the state after under the requests of the halves about `x`
and `y` is the run of the state before under the requests of the needs about `[x y]`.  The requests `L1` in
front are apart in registers pairwise and those at soft labels meet `SoftReqs`; no request of `L1`, `L2` and of
the frames names a register of the needs or is at the soft label of an entry. -/
theorem splW_law : ∀ (T : List Wst) {s s' : GenSf TM}, SplW s s' T → StOK s →
    (∀ t ∈ T, laxIn false t.sur.ned = true) →
    (T.flatMap Wst.regs).Nodup → (∀ x ∈ T.flatMap Wst.regs, x < s.g.re) →
    (∀ x ∈ T.flatMap Wst.regs, HoonMap.get s.g.cond x = none) →
    (∀ t ∈ T, t.o < s.g.bo ∧ (HoonMap.get s.sofp t.o = none → HoonMap.get s.soft t.o = none)) →
    (T.map (·.o)).Nodup →
    (∀ t ∈ T, ∀ p c, HoonMap.get s.sofp t.o = some p → HoonMap.get s.soft p.o = some c →
      noLax t.sur.ned = true ∧ ∀ z ∈ c.req, ∀ r ∈ t.regs, r ∉ flattenNeed z.2.1) →
    StOK s' ∧ s'.soft = s.soft ∧ s.g.bo ≤ s'.g.bo ∧ s.g.re ≤ s'.g.re ∧ s'.g.cond = s.g.cond ∧
    (T.flatMap Wst.nregs).Nodup ∧
    (∀ t ∈ T, ∀ x ∈ t.nregs, x < s'.g.re ∧ (s.g.re ≤ x ∨ x ∈ t.regs)) ∧
    (∀ l, l < s.g.bo → (∀ t ∈ T, t.o ≠ l) → HoonMap.get s'.sofp l = HoonMap.get s.sofp l) ∧
    (∀ t ∈ T, ∀ b ∈ t.hs ++ t.ts,
      (HoonMap.get s.sofp t.o = none ∧ b.1 = t.o ∧ HoonMap.get s'.sofp b.1 = none) ∨
      ∃ p q, HoonMap.get s.sofp t.o = some p ∧ s.g.bo ≤ b.1 ∧ b.1 < s'.g.bo ∧
        HoonMap.get s'.sofp b.1 = some q ∧ q.o = p.o) ∧
    (T.flatMap (Wst.labs s)).Nodup ∧
    ∀ {σ : Type} (w : World σ) (o : Nat) (x y : Noun) (fh ft : Form) (L1 L2 : List Req),
      HoonMap.get s.soft o = none → (∃ b, HoonMap.get (unpM s.g) o = some b ∧ b.par = []) →
      (∀ q ∈ L1 ++ L2 ++ w.frames, ∀ z ∈ flattenNeed q.sur.ned, z < s.g.re ∧ z ∉ T.flatMap Wst.regs) →
      (∀ q ∈ L1 ++ L2 ++ w.frames, q.o < s.g.bo ∧
        ∀ t ∈ T, (HoonMap.get s.sofp t.o).isSome = true → q.o ≠ t.o) →
      L1.Pairwise ApartR → SoftReqs s L1 →
      (∀ q ∈ labs s (L2 ++ w.frames), ∀ r ∈ flattenNeed q.sur.ned, r ∉ regsOf (labs s L1)) →
      RunS w s' (jmp0 o) (L1 ++ (T.flatMap (Wst.news x y fh ft) ++ L2)) =
        RunS w s (jmp0 o) (L1 ++ (T.map (Wst.old x y fh ft) ++ L2))
  | [], s, s', M, hok, _, _, _, _, _, _, _ => by
    cases M
    exact ⟨hok, rfl, Nat.le_refl _, Nat.le_refl _, rfl, List.nodup_nil, (fun t ht => by cases ht),
      (fun l _ _ => rfl), (fun t ht => by cases ht), List.nodup_nil,
      fun w o x y fh ft L1 L2 _ _ _ _ _ _ _ => rfl⟩
  | t :: T, s, s', M, hok, hlax, hnd, hlt, hnc, hT, hlabs, hpc => by
    cases M with
    | @blk _ _ gb o sur sh st hs ts _ hn step hh ht rest =>
    have hnd' : (flattenNeed sur.ned ++ T.flatMap Wst.regs).Nodup := hnd
    obtain ⟨nd1, nd2, nd3⟩ := List.nodup_append.1 hnd'
    have hlt1 : ∀ x ∈ flattenNeed sur.ned, x < s.g.re := fun x hx =>
      hlt x (by rw [List.flatMap_cons]; exact List.mem_append_left _ hx)
    have hlt2 : ∀ x ∈ T.flatMap Wst.regs, x < s.g.re := fun x hx =>
      hlt x (by rw [List.flatMap_cons]; exact List.mem_append_right _ hx)
    obtain ⟨hbo0, hts0⟩ := hT (⟨o, sur, hs, ts⟩ : Wst) (by simp)
    have hbo0 : o < s.g.bo := hbo0
    obtain ⟨K, S, hl, P, hok1, hndn, hregn, hunp1, hrun1⟩ := split_step hok step (hlax (⟨o, sur, hs, ts⟩ : Wst) (by simp)) nd1 hlt1
      (fun x hx => hnc x (by rw [List.flatMap_cons]; exact List.mem_append_left _ hx)) hn (hts0 hn)
    have hre1 : s.g.re ≤ gb.re := P.re_le
    have hcd : gb.cond = s.g.cond := by
      have e := congrArg (fun g : Gen TM => g.cond) P.rest; exact e
    have hbo1 : gb.bo = s.g.bo := by
      have e := congrArg (fun g : Gen TM => g.bo) P.rest; exact e
    have hlabs' : (o :: T.map (·.o)).Nodup := hlabs
    have hkT : ∀ t' ∈ T, t'.o ≠ o := fun t' ht' e =>
      (List.nodup_cons.1 hlabs').1 (List.mem_map.2 ⟨t', ht', e⟩)
    obtain ⟨hok', hso', hbo', hre', hcd', nN, rN, sO, hB, lN, hrun⟩ := splW_law T (s := ⟨gb, s.soft, s.sofp⟩) rest
      hok1 (fun t' ht' => hlax t' (List.mem_cons_of_mem _ ht')) nd2
      (fun x hx => by have := hlt2 x hx; show x < gb.re; omega)
      (fun x hx => by
        show HoonMap.get gb.cond x = none
        rw [hcd]; exact hnc x (by rw [List.flatMap_cons]; exact List.mem_append_right _ hx))
      (fun t' ht' => by
        obtain ⟨h1, h2⟩ := hT t' (List.mem_cons_of_mem _ ht')
        exact ⟨by show t'.o < gb.bo; omega, h2⟩)
      (List.nodup_cons.1 hlabs').2
      (fun t' ht' => hpc t' (List.mem_cons_of_mem _ ht'))
    have hbo'' : gb.bo ≤ s'.g.bo := hbo'
    have hre'' : gb.re ≤ s'.g.re := hre'
    have hsub : (Wst.nregs (⟨o, sur, hs, ts⟩ : Wst)).Sublist (flattenNeed sh.ned ++ flattenNeed st.ned) := by
      rcases hh with rfl | ⟨_, rfl⟩ <;> rcases ht with rfl | ⟨_, rfl⟩ <;> simp [Wst.nregs]
    have hreg1 : ∀ x ∈ Wst.nregs (⟨o, sur, hs, ts⟩ : Wst), x < gb.re ∧ (x ∈ flattenNeed sur.ned ∨ s.g.re ≤ x) :=
      fun x hx => ⟨hregn x (hsub.subset hx), S.regs x (hsub.subset hx)⟩
    have hbs : ∀ b ∈ hs ++ ts, b.1 = o := by
      intro b hb
      rcases List.mem_append.1 hb with hb | hb
      · rcases hh with rfl | ⟨_, rfl⟩
        · rw [List.mem_singleton.1 hb]
        · cases hb
      · rcases ht with rfl | ⟨_, rfl⟩
        · rw [List.mem_singleton.1 hb]
        · cases hb
    have hso0 : HoonMap.get s'.sofp o = none := by
      have := sO o (by show o < gb.bo; omega) hkT
      rw [this]; exact hn
    refine ⟨hok', hso', by omega, by omega, hcd'.trans hcd, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · show (Wst.nregs (⟨o, sur, hs, ts⟩ : Wst) ++ T.flatMap Wst.nregs).Nodup
      refine List.nodup_append.2 ⟨hsub.nodup hndn, nN, fun x hx y hy e => ?_⟩
      subst e
      obtain ⟨t', ht', hy'⟩ := List.mem_flatMap.1 hy
      obtain ⟨_, h2⟩ := rN t' ht' x hy'
      obtain ⟨h0, h1⟩ := hreg1 x hx
      rcases h2 with h2 | h2
      · have : gb.re ≤ x := h2
        omega
      · have hxT : x ∈ T.flatMap Wst.regs := List.mem_flatMap.2 ⟨t', ht', h2⟩
        rcases h1 with h1 | h1
        · exact nd3 x h1 x hxT rfl
        · have := hlt2 x hxT; omega
    · intro t' ht' x hx
      rcases List.mem_cons.1 ht' with rfl | ht'
      · obtain ⟨h0, h1⟩ := hreg1 x hx
        exact ⟨by omega, h1.symm⟩
      · obtain ⟨h1, h2⟩ := rN t' ht' x hx
        refine ⟨h1, ?_⟩
        rcases h2 with h2 | h2
        · have : gb.re ≤ x := h2
          exact Or.inl (by omega)
        · exact Or.inr h2
    · intro l hl0 hne
      exact sO l (by show l < gb.bo; omega) (fun t' ht' => hne t' (List.mem_cons_of_mem _ ht'))
    · intro t' ht' b hb
      rcases List.mem_cons.1 ht' with rfl | ht'
      · have hbo : b.1 = o := hbs b hb
        exact Or.inl ⟨hn, hbo, by rw [hbo]; exact hso0⟩
      · rcases hB t' ht' b hb with h | ⟨p, q, h1, h2, h3, h4, h5⟩
        · exact Or.inl h
        · exact Or.inr ⟨p, q, h1, by have : gb.bo ≤ b.1 := h2; omega, h3, h4, h5⟩
    · show (Wst.labs s (⟨o, sur, hs, ts⟩ : Wst) ++ T.flatMap (Wst.labs s)).Nodup
      have e0 : Wst.labs s (⟨o, sur, hs, ts⟩ : Wst) = [] := by
        unfold Wst.labs
        rw [if_neg (by rw [hn]; simp)]
      rw [e0]; exact lN
    · intro σ w o0 x y fh ft L1 L2 hsf hb hctx hlab hA hS hL2
      obtain ⟨b, hb1, hb2⟩ := hb
      have hctx1 : ∀ q ∈ L1 ++ L2 ++ w.frames, ∀ z ∈ flattenNeed q.sur.ned, z < s.g.re ∧
          z ∉ flattenNeed sur.ned ∧ z ∉ T.flatMap Wst.regs := fun q hq z hz => by
        obtain ⟨h1, h2⟩ := hctx q hq z hz
        rw [List.flatMap_cons] at h2
        exact ⟨h1, fun h => h2 (List.mem_append_left _ h), fun h => h2 (List.mem_append_right _ h)⟩
      have hNo : ∀ q ∈ Wst.news x y fh ft (⟨o, sur, hs, ts⟩ : Wst), q.o = o := fun q hq => by
        obtain ⟨b0, hb0, e1, _⟩ := mem_newsW hq
        rw [e1]; exact hbs b0 hb0
      have hNl : labs s (Wst.news x y fh ft (⟨o, sur, hs, ts⟩ : Wst)) = [] := labs_nil_of (fun q hq => by rw [hNo q hq]; exact hn)
      have hNr : ∀ q ∈ Wst.news x y fh ft (⟨o, sur, hs, ts⟩ : Wst), ∀ z ∈ flattenNeed q.sur.ned,
          z < gb.re ∧ (z ∈ flattenNeed sur.ned ∨ s.g.re ≤ z) := fun q hq z hz => hreg1 z (regs_newsW hq z hz)
      have hlN : labs (⟨gb, s.soft, s.sofp⟩ : GenSf TM) (L1 ++ Wst.news x y fh ft (⟨o, sur, hs, ts⟩ : Wst)) = labs s L1 := by
        show labs s (L1 ++ Wst.news x y fh ft (⟨o, sur, hs, ts⟩ : Wst)) = labs s L1
        rw [labs_append, hNl, List.append_nil]
      have r2 := hrun w o0 x y fh ft (L1 ++ Wst.news x y fh ft (⟨o, sur, hs, ts⟩ : Wst)) L2 hsf
        ⟨⟨b.par, at1 o K o0 ++ b.body, b.fin⟩, by rw [hunp1 o0, hb1]; rfl, hb2⟩
        (fun q hq z hz => by
          show z < gb.re ∧ _
          simp only [List.mem_append] at hq
          rcases hq with ((hq | hq) | hq) | hq
          · obtain ⟨h1, _, h3⟩ := hctx1 q (by simp [hq]) z hz
            exact ⟨by omega, h3⟩
          · obtain ⟨h0, h1⟩ := hNr q hq z hz
            refine ⟨h0, fun h2 => ?_⟩
            rcases h1 with h1 | h1
            · exact nd3 z h1 z h2 rfl
            · have := hlt2 z h2; omega
          · obtain ⟨h1, _, h3⟩ := hctx1 q (by simp [hq]) z hz
            exact ⟨by omega, h3⟩
          · obtain ⟨h1, _, h3⟩ := hctx1 q (by simp [hq]) z hz
            exact ⟨by omega, h3⟩)
        (fun q hq => by
          show q.o < gb.bo ∧ _
          simp only [List.mem_append] at hq
          rcases hq with ((hq | hq) | hq) | hq
          · obtain ⟨h1, h2⟩ := hlab q (by simp [hq])
            exact ⟨by omega, fun t' ht' => h2 t' (List.mem_cons_of_mem _ ht')⟩
          · rw [hNo q hq]
            exact ⟨by omega, fun t' ht' _ e => hkT t' ht' e.symm⟩
          · obtain ⟨h1, h2⟩ := hlab q (by simp [hq])
            exact ⟨by omega, fun t' ht' => h2 t' (List.mem_cons_of_mem _ ht')⟩
          · obtain ⟨h1, h2⟩ := hlab q (by simp [hq])
            exact ⟨by omega, fun t' ht' => h2 t' (List.mem_cons_of_mem _ ht')⟩)
        (List.pairwise_append.2 ⟨hA, pairwise_of_nodup (by rw [regsOf_newsW]; exact hsub.nodup hndn),
          fun a ha b' hb' r hr hr' => by
            obtain ⟨h1, h2, _⟩ := hctx1 a (by simp [ha]) r hr
            rcases (hNr b' hb' r hr').2 with h | h
            · exact h2 h
            · omega⟩)
        (hS.of_labs hlN hre1 (fun _ _ => rfl) rfl)
        (fun q hq r hr => by rw [hlN]; exact hL2 q hq r hr)
      have r1 := hrun1 w o0 x y fh ft L1 (T.map (Wst.old x y fh ft) ++ L2) hsf ⟨b, hb1, hb2⟩
        (fun q hq z hz => by
          simp only [List.mem_append] at hq
          rcases hq with (hq | hq | hq) | hq
          · obtain ⟨h1, h2, _⟩ := hctx1 q (by simp [hq]) z hz
            exact ⟨h1, h2⟩
          · obtain ⟨t', ht', rfl⟩ := List.mem_map.1 hq
            have hzT : z ∈ T.flatMap Wst.regs := List.mem_flatMap.2 ⟨t', ht', hz⟩
            exact ⟨hlt2 z hzT, fun h => nd3 z h z hzT rfl⟩
          · obtain ⟨h1, h2, _⟩ := hctx1 q (by simp [hq]) z hz
            exact ⟨h1, h2⟩
          · obtain ⟨h1, h2, _⟩ := hctx1 q (by simp [hq]) z hz
            exact ⟨h1, h2⟩)
      have hre : ReqEq (Wst.news x y fh ft (⟨o, sur, hs, ts⟩ : Wst)) [(⟨o, sh, x, fh⟩ : Req), ⟨o, st, y, ft⟩] := by
        rcases hh with rfl | ⟨he1, rfl⟩ <;> rcases ht with rfl | ⟨he2, rfl⟩
        · exact ReqEq.refl _
        · exact ReqEq.append (ReqEq.refl [(⟨o, sh, x, fh⟩ : Req)])
            (ReqEq.drop_nop ⟨o, st, y, ft⟩ [] (fun m => fillReq_empty m _ _ _ _ he2)).symm
        · exact (ReqEq.drop_nop ⟨o, sh, x, fh⟩ [⟨o, st, y, ft⟩] (fun m => fillReq_empty m _ _ _ _ he1)).symm
        · exact ((ReqEq.drop_nop ⟨o, sh, x, fh⟩ [⟨o, st, y, ft⟩] (fun m => fillReq_empty m _ _ _ _ he1)).trans
            (ReqEq.drop_nop ⟨o, st, y, ft⟩ [] (fun m => fillReq_empty m _ _ _ _ he2))).symm
      have hab : labs s [(⟨o, sh, x, fh⟩ : Req), ⟨o, st, y, ft⟩] = [] := labs_nil_of (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl | rfl <;> exact hn)
      have eN : RunS w (⟨gb, s.soft, s.sofp⟩ : GenSf TM) (jmp0 o0)
            ((L1 ++ Wst.news x y fh ft (⟨o, sur, hs, ts⟩ : Wst)) ++ (T.map (Wst.old x y fh ft) ++ L2)) =
          RunS w (⟨gb, s.soft, s.sofp⟩ : GenSf TM) (jmp0 o0)
            (L1 ++ ([(⟨o, sh, x, fh⟩ : Req), ⟨o, st, y, ft⟩] ++ (T.map (Wst.old x y fh ft) ++ L2))) := by
        refine RunS_reqEq w _ ?_ ?_
        · rw [List.append_assoc]
          exact ReqEq.append (ReqEq.refl L1) (ReqEq.append hre (ReqEq.refl _))
        · show labs s _ = labs s _
          simp only [List.append_assoc, labs_append, hNl, hab]
      have e1 : L1 ++ (List.flatMap (Wst.news x y fh ft) ((⟨o, sur, hs, ts⟩ : Wst) :: T) ++ L2) =
          (L1 ++ Wst.news x y fh ft (⟨o, sur, hs, ts⟩ : Wst)) ++ (T.flatMap (Wst.news x y fh ft) ++ L2) := by simp
      have e3 : L1 ++ (List.map (Wst.old x y fh ft) ((⟨o, sur, hs, ts⟩ : Wst) :: T) ++ L2) =
          L1 ++ ⟨o, sur, Noun.cell x y, splitForm fh ft sur.ned⟩ :: (T.map (Wst.old x y fh ft) ++ L2) := by
        simp [Wst.old]
      rw [e1, r2, eN, e3]
      exact r1
    | @lab _ s1 _ e bh bt _ hl step rest =>
    have hnd' : (flattenNeed e.sure.ned ++ T.flatMap Wst.regs).Nodup := hnd
    obtain ⟨nd1, nd2, nd3⟩ := List.nodup_append.1 hnd'
    have hlt1 : ∀ x ∈ flattenNeed e.sure.ned, x < s.g.re := fun x hx =>
      hlt x (by rw [List.flatMap_cons]; exact List.mem_append_left _ hx)
    have hlt2 : ∀ x ∈ T.flatMap Wst.regs, x < s.g.re := fun x hx =>
      hlt x (by rw [List.flatMap_cons]; exact List.mem_append_right _ hx)
    have hnc1 : ∀ x ∈ flattenNeed e.sure.ned, HoonMap.get s.g.cond x = none := fun x hx =>
      hnc x (by rw [List.flatMap_cons]; exact List.mem_append_left _ hx)
    obtain ⟨p, hg⟩ := isSome_get hl
    obtain ⟨c0, hc0⟩ := isSome_get (hok.sofp e.o p hg)
    obtain ⟨hnl, hrec0⟩ := hpc (⟨e.o, e.sure, entKeys bh, entKeys bt⟩ : Wst) (by simp) p c0 hg hc0
    obtain ⟨p1, hg1, hok1, hsoft, hcond, hle, hre1, hkeepB, hkeep, hents, hndl, hndr, hregs⟩ :=
      softSplit_st step hok hnl nd1 hlt1 hnc1
    have hpp : p = p1 := by rw [hg] at hg1; exact Option.some.inj hg1
    subst hpp
    have hlabs' : (e.o :: T.map (·.o)).Nodup := hlabs
    have hkT : ∀ t' ∈ T, t'.o ≠ e.o := fun t' ht' e0 =>
      (List.nodup_cons.1 hlabs').1 (List.mem_map.2 ⟨t', ht', e0⟩)
    have hTo : ∀ t' ∈ T, t'.o < s.g.bo := fun t' ht' => (hT t' (List.mem_cons_of_mem _ ht')).1
    have hsp1 : ∀ t' ∈ T, HoonMap.get s1.sofp t'.o = HoonMap.get s.sofp t'.o :=
      fun t' ht' => hkeep t'.o (hTo t' ht') (hkT t' ht')
    obtain ⟨hok', hso', hbo', hre', hcd', nN, rN, sO, hB, lN, hrun⟩ := splW_law T (s := s1) rest hok1
      (fun t' ht' => hlax t' (List.mem_cons_of_mem _ ht')) nd2
      (fun x hx => by have := hlt2 x hx; omega)
      (fun x hx => by rw [hcond]; exact hnc x (by rw [List.flatMap_cons]; exact List.mem_append_right _ hx))
      (fun t' ht' => by
        obtain ⟨h1, h2⟩ := hT t' (List.mem_cons_of_mem _ ht')
        refine ⟨by omega, fun h => ?_⟩
        rw [hsoft]; exact h2 (by rw [← hsp1 t' ht']; exact h))
      (List.nodup_cons.1 hlabs').2
      (fun t' ht' p' c' hp' hc' => by
        rw [hsp1 t' ht'] at hp'; rw [hsoft] at hc'
        exact hpc t' (List.mem_cons_of_mem _ ht') p' c' hp' hc')
    have hkeys : ∀ b ∈ entKeys bh ++ entKeys bt, ∃ b' ∈ bh ++ bt, b'.o = b.1 ∧ b'.sure = b.2 := by
      intro b hb
      unfold entKeys at hb
      rw [← List.map_append] at hb
      obtain ⟨b', hb', rfl⟩ := List.mem_map.1 hb
      exact ⟨b', hb', rfl, rfl⟩
    have hnr : Wst.nregs (⟨e.o, e.sure, entKeys bh, entKeys bt⟩ : Wst) = (bh ++ bt).flatMap fun b => flattenNeed b.sure.ned := by
      simp [Wst.nregs, entKeys, List.flatMap_map]
    have hreg1 : ∀ x ∈ Wst.nregs (⟨e.o, e.sure, entKeys bh, entKeys bt⟩ : Wst), x < s1.g.re ∧ (x ∈ flattenNeed e.sure.ned ∨ s.g.re ≤ x) := by
      intro x hx
      rw [hnr] at hx
      obtain ⟨b, hb, hxb⟩ := List.mem_flatMap.1 hx
      exact hregs b hb x hxb
    refine ⟨hok', hso'.trans hsoft, by omega, by omega, hcd'.trans hcond, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · show (Wst.nregs (⟨e.o, e.sure, entKeys bh, entKeys bt⟩ : Wst) ++ T.flatMap Wst.nregs).Nodup
      refine List.nodup_append.2 ⟨by rw [hnr]; exact hndr, nN, fun x hx y hy e0 => ?_⟩
      subst e0
      obtain ⟨t', ht', hy'⟩ := List.mem_flatMap.1 hy
      obtain ⟨_, h2⟩ := rN t' ht' x hy'
      obtain ⟨h0, h1⟩ := hreg1 x hx
      rcases h2 with h2 | h2
      · omega
      · have hxT : x ∈ T.flatMap Wst.regs := List.mem_flatMap.2 ⟨t', ht', h2⟩
        rcases h1 with h1 | h1
        · exact nd3 x h1 x hxT rfl
        · have := hlt2 x hxT; omega
    · intro t' ht' x hx
      rcases List.mem_cons.1 ht' with rfl | ht'
      · obtain ⟨h0, h1⟩ := hreg1 x hx
        exact ⟨by omega, h1.symm⟩
      · obtain ⟨h1, h2⟩ := rN t' ht' x hx
        refine ⟨h1, ?_⟩
        rcases h2 with h2 | h2
        · exact Or.inl (by omega)
        · exact Or.inr h2
    · intro l hl0 hne
      rw [sO l (by omega) (fun t' ht' => hne t' (List.mem_cons_of_mem _ ht'))]
      exact hkeep l hl0 (fun e0 => hne (⟨e.o, e.sure, entKeys bh, entKeys bt⟩ : Wst) (by simp) e0.symm)
    · intro t' ht' b hb
      rcases List.mem_cons.1 ht' with rfl | ht'
      · obtain ⟨b', hb', e1, _⟩ := hkeys b hb
        obtain ⟨h1, h2, q, hq, hqo⟩ := hents b' hb'
        refine Or.inr ⟨p, q, hg, by rw [← e1]; exact h1, by rw [← e1]; omega, ?_, hqo⟩
        rw [← e1, sO b'.o h2 (fun t'' ht'' => by have := hTo t'' ht''; omega)]; exact hq
      · rcases hB t' ht' b hb with ⟨h1, h2, h3⟩ | ⟨p', q, h1, h2, h3, h4, h5⟩
        · exact Or.inl ⟨by rw [← hsp1 t' ht']; exact h1, h2, h3⟩
        · exact Or.inr ⟨p', q, by rw [← hsp1 t' ht']; exact h1, by omega, h3, h4, h5⟩
    · show (Wst.labs s (⟨e.o, e.sure, entKeys bh, entKeys bt⟩ : Wst) ++ T.flatMap (Wst.labs s)).Nodup
      have e0 : Wst.labs s (⟨e.o, e.sure, entKeys bh, entKeys bt⟩ : Wst) = (bh ++ bt).map (·.o) := by
        unfold Wst.labs
        rw [if_pos hl]
        show (entKeys bh ++ entKeys bt).map (·.1) = _
        unfold entKeys
        rw [← List.map_append, List.map_map]
        rfl
      have e1 : T.flatMap (Wst.labs s) = T.flatMap (Wst.labs s1) :=
        flatMap_congr_mem (fun t' ht' => by unfold Wst.labs; rw [hsp1 t' ht'])
      rw [e0, e1]
      refine List.nodup_append.2 ⟨hndl, lN, fun u hu v hv e2 => ?_⟩
      obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hu
      obtain ⟨h1, h2, _⟩ := hents b hb
      obtain ⟨t', ht', hv'⟩ := List.mem_flatMap.1 hv
      unfold Wst.labs at hv'
      by_cases hs1 : (HoonMap.get s1.sofp t'.o).isSome = true
      · rw [if_pos hs1] at hv'
        obtain ⟨b2, hb2, rfl⟩ := List.mem_map.1 hv'
        rcases hB t' ht' b2 hb2 with ⟨h3, _, _⟩ | ⟨_, _, _, h4, _, _, _⟩
        · rw [h3] at hs1; cases hs1
        · omega
      · rw [if_neg hs1] at hv'; cases hv'
    · intro σ w o0 x y fh ft L1 L2 hsf hb hctx hlab hA hS hL2
      obtain ⟨b, hb1, hb2⟩ := hb
      have ho0 : o0 < s.g.bo := unpM_lt hok (by rw [hb1]; rfl)
      have hctx1 : ∀ q ∈ L1 ++ L2 ++ w.frames, ∀ z ∈ flattenNeed q.sur.ned, z < s.g.re ∧
          z ∉ flattenNeed e.sure.ned ∧ z ∉ T.flatMap Wst.regs := fun q hq z hz => by
        obtain ⟨h1, h2⟩ := hctx q hq z hz
        rw [List.flatMap_cons] at h2
        exact ⟨h1, fun h => h2 (List.mem_append_left _ h), fun h => h2 (List.mem_append_right _ h)⟩
      have ePc : Wst.news x y fh ft (⟨e.o, e.sure, entKeys bh, entKeys bt⟩ : Wst) = bh.map (fun b => (⟨b.o, b.sure, x, fh⟩ : Req)) ++
          bt.map (fun b => (⟨b.o, b.sure, y, ft⟩ : Req)) := by
        unfold Wst.news entKeys
        rw [List.map_map, List.map_map]
        rfl
      have hNo : ∀ q ∈ Wst.news x y fh ft (⟨e.o, e.sure, entKeys bh, entKeys bt⟩ : Wst), s.g.bo ≤ q.o ∧ q.o < s1.g.bo ∧
          ∃ q', HoonMap.get s1.sofp q.o = some q' ∧ q'.o = p.o := by
        intro q hq
        obtain ⟨b0, hb0, e1, _⟩ := mem_newsW hq
        obtain ⟨b', hb', e2, _⟩ := hkeys b0 hb0
        rw [e1, ← e2]; exact hents b' hb'
      have hNr : ∀ q ∈ Wst.news x y fh ft (⟨e.o, e.sure, entKeys bh, entKeys bt⟩ : Wst), ∀ z ∈ flattenNeed q.sur.ned,
          z < s1.g.re ∧ (z ∈ flattenNeed e.sure.ned ∨ s.g.re ≤ z) := fun q hq z hz => hreg1 z (regs_newsW hq z hz)
      -- the requests in front and behind, against the entry
      have hL1o : ∀ q ∈ L1, q.o < s.g.bo ∧ q.o ≠ e.o := fun q hq => by
        obtain ⟨h1, h2⟩ := hlab q (by simp [hq])
        exact ⟨h1, h2 (⟨e.o, e.sure, entKeys bh, entKeys bt⟩ : Wst) (by simp) hl⟩
      have hRo : ∀ q ∈ (T.map (Wst.old x y fh ft) ++ L2) ++ w.frames, q.o ≠ e.o ∧ q.o < s.g.bo := by
        intro q hq
        simp only [List.mem_append] at hq
        rcases hq with (hq | hq) | hq
        · obtain ⟨t', ht', rfl⟩ := List.mem_map.1 hq
          exact ⟨hkT t' ht', hTo t' ht'⟩
        · obtain ⟨h1, h2⟩ := hlab q (by simp [hq])
          exact ⟨h2 (⟨e.o, e.sure, entKeys bh, entKeys bt⟩ : Wst) (by simp) hl, h1⟩
        · obtain ⟨h1, h2⟩ := hlab q (by simp [hq])
          exact ⟨h2 (⟨e.o, e.sure, entKeys bh, entKeys bt⟩ : Wst) (by simp) hl, h1⟩
      have keyR : ∀ q ∈ (T.map (Wst.old x y fh ft) ++ L2) ++ w.frames, (HoonMap.get s.sofp q.o).isSome = true →
          ∀ r ∈ flattenNeed q.sur.ned, r < s.g.re ∧ r ∉ flattenNeed e.sure.ned ∧ r ∉ regsOf (labs s L1) := by
        intro q hq hqs r hr
        simp only [List.mem_append] at hq
        rcases hq with (hq | hq) | hq
        · obtain ⟨t', ht', rfl⟩ := List.mem_map.1 hq
          have hzT : r ∈ T.flatMap Wst.regs := List.mem_flatMap.2 ⟨t', ht', hr⟩
          refine ⟨hlt2 r hzT, fun h => nd3 r h r hzT rfl, fun h => ?_⟩
          obtain ⟨a, ha, hra⟩ := List.mem_flatMap.1 h
          exact (hctx1 a (by simp [mem_labs ha]) r hra).2.2 hzT
        · obtain ⟨h1, h2, _⟩ := hctx1 q (by simp [hq]) r hr
          exact ⟨h1, h2, hL2 q (labs_in (List.mem_append_left _ hq) hqs) r hr⟩
        · obtain ⟨h1, h2, _⟩ := hctx1 q (by simp [hq]) r hr
          exact ⟨h1, h2, hL2 q (labs_in (List.mem_append_right _ hq) hqs) r hr⟩
      have hl1 : labs s1 L1 = labs s L1 :=
        labs_congr (fun q hq => by rw [hkeep q.o (hL1o q hq).1 (hL1o q hq).2])
      -- (1) the entry to the front, in the state before
      have hSE : SoftReqs s (L1 ++ [Wst.old x y fh ft (⟨e.o, e.sure, entKeys bh, entKeys bt⟩ : Wst)]) := by
        refine hS.append (SoftReqs.one nd1 hlt1 (fun p' c' hp' hc' => (hpc (⟨e.o, e.sure, entKeys bh, entKeys bt⟩ : Wst) (by simp) p' c' hp' hc').2)) ?_ ?_
        · intro a ha b' hb' e0
          rw [List.mem_singleton.1 (mem_labs hb')] at e0
          exact (hL1o a (mem_labs ha)).2 e0
        · intro a ha b' hb' r hr hr'
          rw [List.mem_singleton.1 (mem_labs hb')] at hr'
          exact (hctx1 a (by simp [mem_labs ha]) r hr).2.1 hr'
      have hAE : (L1 ++ [Wst.old x y fh ft (⟨e.o, e.sure, entKeys bh, entKeys bt⟩ : Wst)]).Pairwise ApartR :=
        List.pairwise_append.2 ⟨hA, List.pairwise_singleton _ _, fun a ha b' hb' r hr hr' => by
          rw [List.mem_singleton.1 hb'] at hr'
          exact (hctx1 a (by simp [ha]) r hr).2.1 hr'⟩
      have p1 : RunS w s (jmp0 o0) (([Wst.old x y fh ft (⟨e.o, e.sure, entKeys bh, entKeys bt⟩ : Wst)] ++ L1) ++ (T.map (Wst.old x y fh ft) ++ L2)) =
          RunS w s (jmp0 o0) ((L1 ++ [Wst.old x y fh ft (⟨e.o, e.sure, entKeys bh, entKeys bt⟩ : Wst)]) ++ (T.map (Wst.old x y fh ft) ++ L2)) :=
        RunS_perm w hok _ List.perm_append_comm hAE hSE (fun q hq r hr => by
          obtain ⟨k1, k2, k3⟩ := keyR q (mem_labs hq) (labs_some hq) r hr
          refine ⟨k1, fun h => ?_⟩
          rw [labs_append, regsOf_append] at h
          rcases List.mem_append.1 h with h | h
          · exact k3 h
          · obtain ⟨a, ha, hra⟩ := List.mem_flatMap.1 h
            rw [List.mem_singleton.1 (mem_labs ha)] at hra
            exact k2 hra) o0 ho0 hsf
      -- (2) the gate of `+soft-split`
      have g1 := softSplit_run w step hok hnl nd1 hlt1 hnc1 (L1 ++ (T.map (Wst.old x y fh ft) ++ L2))
        (fun q hq => by
          rw [List.append_assoc] at hq
          rcases List.mem_append.1 hq with hq | hq
          · exact ⟨(hL1o q hq).2, (hL1o q hq).1⟩
          · exact hRo q hq)
        (fun q hq r hr => by
          rw [List.append_assoc] at hq
          rcases List.mem_append.1 hq with hq | hq
          · obtain ⟨h1, h2, _⟩ := hctx1 q (by simp [hq]) r hr
            exact ⟨h1, h2⟩
          · simp only [List.mem_append] at hq
            rcases hq with (hq | hq) | hq
            · obtain ⟨t', ht', rfl⟩ := List.mem_map.1 hq
              have hzT : r ∈ T.flatMap Wst.regs := List.mem_flatMap.2 ⟨t', ht', hr⟩
              exact ⟨hlt2 r hzT, fun h => nd3 r h r hzT rfl⟩
            · obtain ⟨h1, h2, _⟩ := hctx1 q (by simp [hq]) r hr
              exact ⟨h1, h2⟩
            · obtain ⟨h1, h2, _⟩ := hctx1 q (by simp [hq]) r hr
              exact ⟨h1, h2⟩)
        (fun p' c' hp' hc' => (hpc (⟨e.o, e.sure, entKeys bh, entKeys bt⟩ : Wst) (by simp) p' c' hp' hc').2)
        x y (splitForm fh ft e.sure.ned) fh ft o0 ho0 hsf
      -- (3) the pieces behind the requests in front, in the state after the gate
      have hSN : SoftReqs s1 (L1 ++ Wst.news x y fh ft (⟨e.o, e.sure, entKeys bh, entKeys bt⟩ : Wst)) := by
        refine (hS.of_labs hl1 hre1
          (fun q hq => hkeep q.o (hL1o q (mem_labs hq)).1 (hL1o q (mem_labs hq)).2) hsoft).append ?_ ?_ ?_
        · refine ⟨?_, ?_, fun q hq r hr => (hNr q (mem_labs hq) r hr).1,
            fun q hq p' c' hp' hc' z hz r hr hrz => ?_⟩
          · have hsub : (labs s1 (Wst.news x y fh ft (⟨e.o, e.sure, entKeys bh, entKeys bt⟩ : Wst))).Sublist (Wst.news x y fh ft (⟨e.o, e.sure, entKeys bh, entKeys bt⟩ : Wst)) := List.filter_sublist
            have eo : (Wst.news x y fh ft (⟨e.o, e.sure, entKeys bh, entKeys bt⟩ : Wst)).map (·.o) = (bh ++ bt).map (·.o) := by
              rw [ePc]; simp [Function.comp_def]
            exact (hsub.map _).nodup (by rw [eo]; exact hndl)
          · exact (sublist_regsOf List.filter_sublist).nodup (by rw [regsOf_newsW, hnr]; exact hndr)
          · obtain ⟨_, _, q', hq', hqo⟩ := hNo q (mem_labs hq)
            rw [hq'] at hp'
            cases hp'
            rw [hsoft, hqo, hc0] at hc'
            cases hc'
            rcases (hNr q (mem_labs hq) r hr).2 with h | h
            · exact hrec0 z hz r h hrz
            · have := (hok.soft.req p.o c0 hc0 z hz).2 r hrz; omega
        · intro a ha b' hb' e0
          have h1 := (hL1o a (mem_labs ha)).1
          have h2 := (hNo b' (mem_labs hb')).1
          omega
        · intro a ha b' hb' r hr hr'
          obtain ⟨h1, h2, _⟩ := hctx1 a (by simp [mem_labs ha]) r hr
          rcases (hNr b' (mem_labs hb') r hr').2 with h | h
          · exact h2 h
          · omega
      have hAN : (L1 ++ Wst.news x y fh ft (⟨e.o, e.sure, entKeys bh, entKeys bt⟩ : Wst)).Pairwise ApartR :=
        List.pairwise_append.2 ⟨hA, pairwise_of_nodup (by rw [regsOf_newsW, hnr]; exact hndr),
          fun a ha b' hb' r hr hr' => by
            obtain ⟨h1, h2, _⟩ := hctx1 a (by simp [ha]) r hr
            rcases (hNr b' hb' r hr').2 with h | h
            · exact h2 h
            · omega⟩
      have hTN : ∀ q ∈ labs s1 ((T.map (Wst.old x y fh ft) ++ L2) ++ w.frames), ∀ r ∈ flattenNeed q.sur.ned,
          r < s1.g.re ∧ r ∉ regsOf (labs s1 (L1 ++ Wst.news x y fh ft (⟨e.o, e.sure, entKeys bh, entKeys bt⟩ : Wst))) := by
        intro q hq r hr
        have hqm := mem_labs hq
        have hqs : (HoonMap.get s.sofp q.o).isSome = true := by
          rw [← hkeep q.o (hRo q hqm).2 (hRo q hqm).1]; exact labs_some hq
        obtain ⟨k1, k2, k3⟩ := keyR q hqm hqs r hr
        refine ⟨by omega, fun h => ?_⟩
        rw [labs_append, regsOf_append, hl1] at h
        rcases List.mem_append.1 h with h | h
        · exact k3 h
        · obtain ⟨a, ha, hra⟩ := List.mem_flatMap.1 h
          rcases (hNr a (mem_labs ha) r hra).2 with h' | h'
          · exact k2 h'
          · omega
      have p2 : RunS w s1 (jmp0 o0) ((Wst.news x y fh ft (⟨e.o, e.sure, entKeys bh, entKeys bt⟩ : Wst) ++ L1) ++ (T.map (Wst.old x y fh ft) ++ L2)) =
          RunS w s1 (jmp0 o0) ((L1 ++ Wst.news x y fh ft (⟨e.o, e.sure, entKeys bh, entKeys bt⟩ : Wst)) ++ (T.map (Wst.old x y fh ft) ++ L2)) :=
        RunS_perm w hok1 _ List.perm_append_comm hAN hSN hTN o0 (by omega) (by rw [hsoft]; exact hsf)
      -- (4) the rest of the walk
      obtain ⟨b1, hb11, hb12⟩ := hkeepB o0 b hb1
      have r2 := hrun w o0 x y fh ft (L1 ++ Wst.news x y fh ft (⟨e.o, e.sure, entKeys bh, entKeys bt⟩ : Wst)) L2 (by rw [hsoft]; exact hsf) ⟨b1, hb11, hb12.trans hb2⟩
        (fun q hq z hz => by
          simp only [List.mem_append] at hq
          rcases hq with ((hq | hq) | hq) | hq
          · obtain ⟨h1, _, h3⟩ := hctx1 q (by simp [hq]) z hz
            exact ⟨by omega, h3⟩
          · obtain ⟨h0, h1⟩ := hNr q hq z hz
            refine ⟨h0, fun h2 => ?_⟩
            rcases h1 with h1 | h1
            · exact nd3 z h1 z h2 rfl
            · have := hlt2 z h2; omega
          · obtain ⟨h1, _, h3⟩ := hctx1 q (by simp [hq]) z hz
            exact ⟨by omega, h3⟩
          · obtain ⟨h1, _, h3⟩ := hctx1 q (by simp [hq]) z hz
            exact ⟨by omega, h3⟩)
        (fun q hq => by
          simp only [List.mem_append] at hq
          rcases hq with ((hq | hq) | hq) | hq
          · obtain ⟨h1, h2⟩ := hlab q (by simp [hq])
            exact ⟨by omega, fun t' ht' hs' => h2 t' (List.mem_cons_of_mem _ ht') (by rw [← hsp1 t' ht']; exact hs')⟩
          · obtain ⟨h1, h2, _⟩ := hNo q hq
            exact ⟨h2, fun t' ht' _ e0 => by have := hTo t' ht'; omega⟩
          · obtain ⟨h1, h2⟩ := hlab q (by simp [hq])
            exact ⟨by omega, fun t' ht' hs' => h2 t' (List.mem_cons_of_mem _ ht') (by rw [← hsp1 t' ht']; exact hs')⟩
          · obtain ⟨h1, h2⟩ := hlab q (by simp [hq])
            exact ⟨by omega, fun t' ht' hs' => h2 t' (List.mem_cons_of_mem _ ht') (by rw [← hsp1 t' ht']; exact hs')⟩)
        hAN hSN
        (fun q hq r hr => (hTN q (labs_in (by
            have := mem_labs hq
            simp only [List.mem_append] at this ⊢
            rcases this with h | h
            · exact Or.inl (Or.inr h)
            · exact Or.inr h) (labs_some hq)) r hr).2)
      have e1 : L1 ++ (List.flatMap (Wst.news x y fh ft) ((⟨e.o, e.sure, entKeys bh, entKeys bt⟩ : Wst) :: T) ++ L2) =
          (L1 ++ Wst.news x y fh ft (⟨e.o, e.sure, entKeys bh, entKeys bt⟩ : Wst)) ++ (T.flatMap (Wst.news x y fh ft) ++ L2) := by simp
      have e2 : (Wst.news x y fh ft (⟨e.o, e.sure, entKeys bh, entKeys bt⟩ : Wst) ++ L1) ++ (T.map (Wst.old x y fh ft) ++ L2) = (bh.map (fun b => (⟨b.o, b.sure, x, fh⟩ : Req)) ++
          bt.map (fun b => (⟨b.o, b.sure, y, ft⟩ : Req))) ++ (L1 ++ (T.map (Wst.old x y fh ft) ++ L2)) := by
        rw [ePc, List.append_assoc]
      have e3 : L1 ++ (List.map (Wst.old x y fh ft) ((⟨e.o, e.sure, entKeys bh, entKeys bt⟩ : Wst) :: T) ++ L2) = (L1 ++ [Wst.old x y fh ft (⟨e.o, e.sure, entKeys bh, entKeys bt⟩ : Wst)]) ++ (T.map (Wst.old x y fh ft) ++ L2) := by
        simp
      rw [e1, r2, ← p2, e2, g1, e3, ← p1]
      rfl

end Formalization.SkaModel.RunSpec
