import proofs.Sound.Run.RunSoftPerm
import proofs.Sound.Run.RunShapeStep
import proofs.Sound.Run.RunEntStep
import proofs.Sound.Run.RunInto
import proofs.Sound.Run.RunBlkCelSplit

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]
variable {blQ : Type} {blT : Formalization.SkaModel.Frame → blQ} {blO : Formalization.SkaModel.Frame → Formalization.SkaModel.Frame} {blG : Formalization.SkaModel.Trace → Prop} [Formalization.SkaModel.RunSpec.BlurAt blT blO blG]

/-! # (SPLIT) for a need with entries at soft labels: the walk

`+split` walks the entries of the need.  An entry at a block is split at its block (`split_step`); an
entry at a soft label is split at the block of the bond of its call (`softSplit_run`, the entry first among the
requests).  The walk chains the two kinds of steps; a request at a soft label is moved to the front of the list and
back by `RunS_perm` ((NODES)).

1. `SoftReqs.of_labs`, `SoftReqs.append`: tools.
2. `softSplit_st`: the state after `+soft-split` of one entry.
3. `Wst`, `Walk`: the steps of a walk, for `+split` and for `+into`.  `Walk.law`: **the law of a walk**, from the
   laws of its step (`StepLaw`).  `splitLaw`: the step of `+split` meets them.
4. `splitLS_splW`: `+split` of the model is such a walk.  `split_runS`: **(SPLIT), the run line, for a need with
   entries at soft labels**.
-/

set_option maxRecDepth 8000

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.Compiler (TreapMap)
open Lazy

variable {σ : Type}
variable {gul : Noun}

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

/-! ## 1b. The halves of a need with no pair of two `%none`s -/

theorem laxIn_noLax : ∀ (n : Need), noLax n = true → laxIn false n = true
  | Need.none, _ => rfl
  | Need.this _, _ => rfl
  | Need.pair p q, h => by
    simp only [noLax, Bool.and_eq_true] at h
    simp [laxIn, laxIn_noLax p h.1, laxIn_noLax q h.2]
  | Need.both _ p q, h => by
    simp only [noLax, Bool.and_eq_true] at h
    simp [laxIn, laxIn_noLax p h.1, laxIn_noLax q h.2]
  | Need.lax _ _ _ _, h => by simp [noLax] at h

theorem MustL.noPNN {N : Nat} {h nh : Need} {hr : Nat} {Kh : List Pole} (M : MustL N h hr nh Kh)
    (hn : NoPNN h) : NoPNN nh := by
  cases M with
  | both _ h t => exact hn
  | this _ => exact hn
  | pair p q _ hw => exact hn.2
  | none _ hw => trivial
  | lax g r h t _ hw => trivial

theorem SplitL.noPNN {N : Nat} {ned nh nt : Need} {K : List Pole} (S : SplitL N ned nh nt K)
    (hn : NoPNN ned) : NoPNN nh ∧ NoPNN nt := by
  cases S with
  | pair _ _ => exact hn.2
  | none => exact ⟨trivial, trivial⟩
  | this r h t hh ht hne => exact ⟨trivial, trivial⟩
  | both r mh mt hne => exact ⟨mh.noPNN hn.1, mt.noPNN hn.2⟩
  | lax g r h t => exact hn

theorem MustL.noBNN {N : Nat} {h nh : Need} {hr : Nat} {Kh : List Pole} (M : MustL N h hr nh Kh)
    (hn : NoPNN h) (hb : NoBNN h) : NoBNN nh := by
  cases M with
  | both _ h t => exact hb
  | this _ => exact hb
  | pair p q _ hw => exact ⟨hn.1, hb.1, hb.2⟩
  | none _ hw => trivial
  | lax g r h t _ hw => trivial

theorem SplitL.noBNN {N : Nat} {ned nh nt : Need} {K : List Pole} (S : SplitL N ned nh nt K)
    (hn : NoPNN ned) (hb : NoBNN ned) : NoBNN nh ∧ NoBNN nt := by
  cases S with
  | pair _ _ => exact hb
  | none => exact ⟨trivial, trivial⟩
  | this r h t hh ht hne => exact ⟨trivial, trivial⟩
  | both r mh mt hne => exact ⟨mh.noBNN hn.1 hb.2.1, mt.noBNN hn.2 hb.2.2⟩
  | lax g r h t => exact hb

/-! ## 2. The state after `+soft-split` of one entry -/

set_option maxHeartbeats 800000 in
/-- **The state after `+soft-split`** of the entry `e` at a soft label of the call `p.o`: well
formed, the same soft calls and proxies, every old block with its parameters; the label of the entry is retired
and every other old label is as it was; the pieces are at new labels of the same call, each once; their
registers are those of the entry or new, each named once; the tags are as they were, and the open code of
every block but that of the bond of the call is as it was. -/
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
      (∀ b ∈ bh ++ bt, ∀ r ∈ flattenNeed b.sure.ned, r < s'.g.re ∧ (r ∈ flattenNeed e.sure.ned ∨ s.g.re ≤ r)) ∧
      s'.g.tags = s.g.tags ∧
      (∀ x, x ≠ p.o → HoonMap.get (unpM s'.g) x = HoonMap.get (unpM s.g) x) ∧
      (∀ b ∈ bh ++ bt, noLax b.sure.ned = true ∧
        (NoPNN e.sure.ned → NoPNN b.sure.ned ∧ (NoBNN e.sure.ned → NoBNN b.sure.ned))) := by
  haveI : Formalization.SkaModel.Comp.LibAt Formalization.SkaModel.Comp.libRow := ⟨⟩
  obtain ⟨p, sh, st, g1, K, hg, hl, hs, ⟨s3, e3, e4⟩, S, hprep, hnd', hregs, hK, nl1, nl2, hcut⟩ :=
    softSplit_gate h hok.nodrop hnl hnd hreg
  obtain ⟨hok', hsoft, hgg, hle, hgone, hkeep, hnew, hents, hndl⟩ := softSplit_ok hok hg hprep hK S.pure e3 e4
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
  have hu := unpM_prep hprep (fun z q hq y hy => by
      by_cases hz : z = p.o
      · rw [ite_eq_left hz] at hq
        rcases S.opRegs q hq y hy with h1 | h1
        · exact hnc y h1
        · rcases (hregs y h1).2 with h2 | h2
          · exact hnc y h2
          · exact cond_none_of_ge hok h2
      · rw [ite_eq_right hz] at hq; cases hq)
  refine ⟨p, hg, hok', hsoft, hcond, hle, by rw [hre]; exact hprep.re_le, ?_, hkeep,
    fun b hb => by obtain ⟨h1, h2, _, h4⟩ := hents b hb; exact ⟨h1, h2, h4⟩, hndl, ?_, ?_,
    by rw [hgg]; show g1.tags = _; rw [hprep.rest], ?_, ?_⟩
  · intro x b hb
    rw [hunp1, hu x, hb]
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
  · intro x hx
    rw [hunp1, hu x]
    cases HoonMap.get (unpM s.g) x with
    | none => rfl
    | some b => simp only [Option.map_some, ite_eq_right hx, List.nil_append]
  · intro b hb
    rcases List.mem_append.1 hb with hb | hb
    · rw [hsh b hb]; exact ⟨nl1, fun hn => ⟨(S.noPNN hn).1, fun hb => (S.noBNN hn hb).1⟩⟩
    · rw [hst b hb]; exact ⟨nl2, fun hn => ⟨(S.noPNN hn).2, fun hb => (S.noBNN hn hb).2⟩⟩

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
/-- The request about `x` of the need that is taken apart, in the form that the step leaves: `F` of the forms of
the two parts. -/
def Wst.old (F : Form → Form → Need → Form) (x : Noun) (fh ft : Form) (t : Wst) : Req :=
  ⟨t.o, t.sur, x, F fh ft t.sur.ned⟩
/-- The registers of the need of a step. -/
def Wst.regs (t : Wst) : List Nat := flattenNeed t.sur.ned
/-- The registers of the halves. -/
def Wst.nregs (t : Wst) : List Nat := (t.hs ++ t.ts).flatMap fun b => flattenNeed b.2.ned
/-- The new labels of a step at a soft label. -/
def Wst.labs (s : GenSf TM) (t : Wst) : List Nat :=
  if (HoonMap.get s.sofp t.o).isSome = true then (t.hs ++ t.ts).map (·.1) else []

/-- The two functions that a walk over the entries of a need applies: `blk` at the block of an entry that is no
soft label (`+split-sure`, `+into-sure`), `lab` at an entry at a soft label (`+soft-split`, `+soft-into`). -/
structure StepFn where
  blk : Sure LS → Nat → Gen TM → Option ((Sure LS × Sure LS) × Gen TM)
  lab : LazyEnt LS → GenSf TM → Option ((List (LazyEnt LS) × List (LazyEnt LS)) × GenSf TM)

/-- The states of a walk over entries with the step `S`.  A need of a step at a block that asks nothing may be left
out.  In a step, `hs` are the requests of the first part (the head, or the new part of the edit) and `ts` those of
the second (the tail, or the edited noun). -/
inductive Walk (S : StepFn) : GenSf TM → GenSf TM → List Wst → Prop
  | nil (s : GenSf TM) : Walk S s s []
  | blk {s s' : GenSf TM} {gb : Gen TM} {o : Nat} {sur sh st : Sure LS} {hs ts : List (Nat × Sure LS)}
      {T : List Wst} (hn : HoonMap.get s.sofp o = none)
      (step : S.blk sur o s.g = some ((sh, st), gb))
      (hh : hs = [(o, sh)] ∨ (sureEmpty sh = true ∧ hs = []))
      (ht : ts = [(o, st)] ∨ (sureEmpty st = true ∧ ts = []))
      (rest : Walk S ⟨gb, s.soft, s.sofp⟩ s' T) : Walk S s s' (⟨o, sur, hs, ts⟩ :: T)
  | lab {s s1 s' : GenSf TM} {e : LazyEnt LS} {bh bt : List (LazyEnt LS)} {T : List Wst}
      (hl : (HoonMap.get s.sofp e.o).isSome = true)
      (step : S.lab e s = some ((bh, bt), s1))
      (rest : Walk S s1 s' T) : Walk S s s' (⟨e.o, e.sure, entKeys bh, entKeys bt⟩ :: T)

/-- The walk of `+split`. -/
abbrev SplW := Walk ⟨splitSure, softSplit⟩

/-- **The labels behind a walk of `+split`** (for (REQ-NODES)). -/
theorem SplW.labSub : ∀ {s s' : GenSf TM} {T : List Wst}, SplW s s' T → LabSub s s' := by
  intro s s' T M
  induction M with
  | nil s => exact LabSub.of_eq rfl
  | blk _ _ _ _ _ ih => exact (LabSub.of_eq rfl).trans ih
  | lab _ step _ ih => exact (softSplit_labSub step).trans ih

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

/-- **The laws of a step**, which the law of a walk asks for.  `E x y z`: the noun `x` has the parts `y` and `z`;
`F` gives the form that the step leaves from the forms of the parts.  `blk` is the step at a block, `lab` the state
after the step at a soft label, `run` the run of that state with the entry first among the requests. -/
structure StepLaw (S : StepFn) (E : Noun → Noun → Noun → Prop) (F : Form → Form → Need → Form) : Prop where
  blk : ∀ {s : GenSf TM} {gb : Gen TM} {o : Nat} {sur sh st : Sure LS}, StOK s →
    S.blk sur o s.g = some ((sh, st), gb) → laxIn false sur.ned = true →
    (flattenNeed sur.ned).Nodup → (∀ x ∈ flattenNeed sur.ned, x < s.g.re) →
    (∀ x ∈ flattenNeed sur.ned, HoonMap.get s.g.cond x = none) →
    HoonMap.get s.sofp o = none → HoonMap.get s.soft o = none →
    (∀ o' c, HoonMap.get s.soft o' = some c → c.plain ≠ o ∧ c.last ≠ o) →
    ∃ K, Prep (at1 o K) s.g gb ∧ StOK ⟨gb, s.soft, s.sofp⟩ ∧
    (flattenNeed sh.ned ++ flattenNeed st.ned).Nodup ∧
    (∀ z ∈ flattenNeed sh.ned ++ flattenNeed st.ned, z < gb.re ∧ (z ∈ flattenNeed sur.ned ∨ s.g.re ≤ z)) ∧
    (∀ x, HoonMap.get (unpM gb) x =
      (HoonMap.get (unpM s.g) x).map fun b => ⟨b.par, at1 o K x ++ b.body, b.fin⟩) ∧
    (laxIn false sh.ned = true ∧ laxIn false st.ned = true) ∧
    (NoPNN sur.ned → (NoPNN sh.ned ∧ NoPNN st.ned) ∧ (NoBNN sur.ned → NoBNN sh.ned ∧ NoBNN st.ned)) ∧
    ∀ {σ : Type} (w : World σ) (o0 : Nat) (x y z : Noun) (fh ft : Form) (L1 L2 : List Req), E x y z →
      HoonMap.get s.soft o0 = none →
      (∃ b, HoonMap.get (unpM s.g) o0 = some b ∧ b.par = []) →
      (∀ q ∈ L1 ++ L2 ++ w.frames, ∀ z ∈ flattenNeed q.sur.ned, z < s.g.re ∧ z ∉ flattenNeed sur.ned) →
      RunS (gul := gul) w ⟨gb, s.soft, s.sofp⟩ (jmp0 o0) (L1 ++ ⟨o, sh, y, fh⟩ :: ⟨o, st, z, ft⟩ :: L2) =
        RunS (gul := gul) w s (jmp0 o0) (L1 ++ ⟨o, sur, x, F fh ft sur.ned⟩ :: L2)
  lab : ∀ {e : LazyEnt LS} {s s' : GenSf TM} {bh bt : List (LazyEnt LS)},
    S.lab e s = some ((bh, bt), s') → StOK s → noLax e.sure.ned = true →
    (flattenNeed e.sure.ned).Nodup → (∀ r ∈ flattenNeed e.sure.ned, r < s.g.re) →
    (∀ r ∈ flattenNeed e.sure.ned, HoonMap.get s.g.cond r = none) →
    LabSub s s' ∧
    (∀ p, HoonMap.get s.sofp e.o = some p → ∀ b ∈ bh ++ bt, ∀ q, HoonMap.get s'.sofp b.o = some q →
      EntTr s.g.re p e.sure.ned q b.sure.ned) ∧
    ∃ p, HoonMap.get s.sofp e.o = some p ∧ StOK s' ∧ s'.soft = s.soft ∧ s'.g.cond = s.g.cond ∧
      s.g.bo ≤ s'.g.bo ∧ s.g.re ≤ s'.g.re ∧
      (∀ x b, HoonMap.get (unpM s.g) x = some b → ∃ b', HoonMap.get (unpM s'.g) x = some b' ∧ b'.par = b.par) ∧
      (∀ l, l < s.g.bo → l ≠ e.o → HoonMap.get s'.sofp l = HoonMap.get s.sofp l) ∧
      (∀ b ∈ bh ++ bt, s.g.bo ≤ b.o ∧ b.o < s'.g.bo ∧ ∃ q, HoonMap.get s'.sofp b.o = some q ∧ q.o = p.o) ∧
      ((bh ++ bt).map (·.o)).Nodup ∧
      ((bh ++ bt).flatMap fun b => flattenNeed b.sure.ned).Nodup ∧
      (∀ b ∈ bh ++ bt, ∀ r ∈ flattenNeed b.sure.ned, r < s'.g.re ∧ (r ∈ flattenNeed e.sure.ned ∨ s.g.re ≤ r)) ∧
      s'.g.tags = s.g.tags ∧
      (∀ x, x ≠ p.o → HoonMap.get (unpM s'.g) x = HoonMap.get (unpM s.g) x) ∧
      (∀ b ∈ bh ++ bt, noLax b.sure.ned = true ∧
        (NoPNN e.sure.ned → NoPNN b.sure.ned ∧ (NoBNN e.sure.ned → NoBNN b.sure.ned)))
  run : ∀ {σ : Type} (w : World σ) {e : LazyEnt LS} {s s' : GenSf TM} {bh bt : List (LazyEnt LS)},
    S.lab e s = some ((bh, bt), s') → StOK s → noLax e.sure.ned = true →
    (flattenNeed e.sure.ned).Nodup → (∀ r ∈ flattenNeed e.sure.ned, r < s.g.re) →
    (∀ r ∈ flattenNeed e.sure.ned, HoonMap.get s.g.cond r = none) →
    ∀ (R : List Req), (∀ q ∈ R ++ w.frames, q.o ≠ e.o ∧ q.o < s.g.bo) →
    (∀ q ∈ R ++ w.frames, ∀ r ∈ flattenNeed q.sur.ned, r < s.g.re ∧ r ∉ flattenNeed e.sure.ned) →
    (∀ p c, HoonMap.get s.sofp e.o = some p → HoonMap.get s.soft p.o = some c →
      ∀ z ∈ c.req, ∀ r ∈ flattenNeed e.sure.ned, r ∉ flattenNeed z.2.1) →
    ∀ (y z x : Noun), E x y z → ∀ (f fh ft : Form) (o : Nat), o < s.g.bo → HoonMap.get s.soft o = none →
    RunS (gul := gul) w s' (jmp0 o) (bh.map (fun b => (⟨b.o, b.sure, y, fh⟩ : Req)) ++
        bt.map (fun b => (⟨b.o, b.sure, z, ft⟩ : Req)) ++ R) =
      RunS (gul := gul) w s (jmp0 o) ((⟨e.o, e.sure, x, f⟩ : Req) :: R)

set_option maxHeartbeats 6400000 in
/-- **The law of a walk** over entries at blocks and at soft labels, for a step that meets `StepLaw`.  The state
after is well formed, with the same soft calls and proxies.  The parts name registers of the needs they come from or
new ones, none twice.  An old label that is no entry is as it was; a part is at the block of its entry, or at a new
label of the call of its entry, each new label once.  Every old block stays with its parameters; the open code of a
block that is no block of an entry and no block of the bond of the call of an entry is as it was; the tags are as
they were.  The run of the state after under the requests of the parts about `dn` and `rn` is the run of the state
before under the requests of the needs about `xn`.  The requests `L1` in front are apart in registers pairwise and
those at soft labels meet `SoftReqs`; no request of `L1`, `L2` and of the frames names a register of the needs or is
at the soft label of an entry. -/
theorem Walk.law {S : StepFn} {E : Noun → Noun → Noun → Prop} {F : Form → Form → Need → Form}
    (Λ : StepLaw (gul := gul) S E F) : ∀ (T : List Wst) {s s' : GenSf TM}, Walk S s s' T → StOK s →
    (∀ t ∈ T, laxIn false t.sur.ned = true) →
    (T.flatMap Wst.regs).Nodup → (∀ x ∈ T.flatMap Wst.regs, x < s.g.re) →
    (∀ x ∈ T.flatMap Wst.regs, HoonMap.get s.g.cond x = none) →
    (∀ t ∈ T, t.o < s.g.bo ∧ (HoonMap.get s.sofp t.o = none → HoonMap.get s.soft t.o = none)) →
    (T.map (·.o)).Nodup →
    (∀ t ∈ T, ∀ p c, HoonMap.get s.sofp t.o = some p → HoonMap.get s.soft p.o = some c →
      noLax t.sur.ned = true ∧ ∀ z ∈ c.req, ∀ r ∈ t.regs, r ∉ flattenNeed z.2.1) →
    (∀ t ∈ T, ∀ o' c, HoonMap.get s.soft o' = some c → c.plain ≠ t.o ∧ c.last ≠ t.o) →
    LabSub s s' ∧
    StOK s' ∧ s'.soft = s.soft ∧ s.g.bo ≤ s'.g.bo ∧ s.g.re ≤ s'.g.re ∧ s'.g.cond = s.g.cond ∧
    (T.flatMap Wst.nregs).Nodup ∧
    (∀ t ∈ T, ∀ x ∈ t.nregs, x < s'.g.re ∧ (s.g.re ≤ x ∨ x ∈ t.regs)) ∧
    (∀ l, l < s.g.bo → (∀ t ∈ T, t.o ≠ l) → HoonMap.get s'.sofp l = HoonMap.get s.sofp l) ∧
    (∀ t ∈ T, ∀ b ∈ t.hs ++ t.ts,
      (HoonMap.get s.sofp t.o = none ∧ b.1 = t.o ∧ HoonMap.get s'.sofp b.1 = none) ∨
      ∃ p q, HoonMap.get s.sofp t.o = some p ∧ s.g.bo ≤ b.1 ∧ b.1 < s'.g.bo ∧
        HoonMap.get s'.sofp b.1 = some q ∧ q.o = p.o ∧ EntTr s.g.re p t.sur.ned q b.2.ned) ∧
    (T.flatMap (Wst.labs s)).Nodup ∧
    (∀ x b, HoonMap.get (unpM s.g) x = some b → ∃ b', HoonMap.get (unpM s'.g) x = some b' ∧ b'.par = b.par) ∧
    (∀ x, (∀ t ∈ T, t.o ≠ x ∧ ∀ p, HoonMap.get s.sofp t.o = some p → p.o ≠ x) →
      HoonMap.get (unpM s'.g) x = HoonMap.get (unpM s.g) x) ∧
    s'.g.tags = s.g.tags ∧
    ((T.flatMap Wst.hs).map (·.1)).Nodup ∧ ((T.flatMap Wst.ts).map (·.1)).Nodup ∧
    (∀ a ∈ T.flatMap Wst.hs, ∀ b ∈ T.flatMap Wst.ts, a.1 = b.1 → HoonMap.get s'.sofp a.1 = none) ∧
    (∀ t ∈ T, ∀ b ∈ t.hs ++ t.ts, laxIn false b.2.ned = true ∧
      (NoPNN t.sur.ned → NoPNN b.2.ned ∧ (NoBNN t.sur.ned → NoBNN b.2.ned)) ∧
      (b.1 ≠ t.o → noLax b.2.ned = true)) ∧
    ∀ {σ : Type} (w : World σ) (o : Nat) (xn dn rn : Noun) (fd fr : Form) (L1 L2 : List Req),
      E xn dn rn →
      HoonMap.get s.soft o = none → (∃ b, HoonMap.get (unpM s.g) o = some b ∧ b.par = []) →
      (∀ q ∈ L1 ++ L2 ++ w.frames, ∀ z ∈ flattenNeed q.sur.ned, z < s.g.re ∧ z ∉ T.flatMap Wst.regs) →
      (∀ q ∈ L1 ++ L2 ++ w.frames, q.o < s.g.bo ∧
        ∀ t ∈ T, (HoonMap.get s.sofp t.o).isSome = true → q.o ≠ t.o) →
      L1.Pairwise ApartR → SoftReqs s L1 →
      (∀ q ∈ labs s (L2 ++ w.frames), ∀ r ∈ flattenNeed q.sur.ned, r ∉ regsOf (labs s L1)) →
      RunS (gul := gul) w s' (jmp0 o) (L1 ++ (T.flatMap (Wst.news dn rn fd fr) ++ L2)) =
        RunS (gul := gul) w s (jmp0 o) (L1 ++ (T.map (Wst.old F xn fd fr) ++ L2))
  | [], s, s', M, hok, _, _, _, _, _, _, _, _ => by
    cases M
    exact ⟨LabSub.of_eq rfl, hok, rfl, Nat.le_refl _, Nat.le_refl _, rfl, List.nodup_nil, (fun t ht => by cases ht),
      (fun l _ _ => rfl), (fun t ht => by cases ht), List.nodup_nil,
      (fun x b hb => ⟨b, hb, rfl⟩), (fun _ _ => rfl), rfl,
      List.nodup_nil, List.nodup_nil, (fun a ha => by cases ha), (fun t ht => by cases ht),
      fun w o xn dn rn fd fr L1 L2 _ _ _ _ _ _ _ _ => rfl⟩
  | t :: T, s, s', M, hok, hlax, hnd, hlt, hnc, hT, hlabs, hpc, hPl => by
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
    obtain ⟨K, P, hok1, hndn, hregn, hunp1, hl2, hpn, hrun1⟩ := Λ.blk hok step (hlax (⟨o, sur, hs, ts⟩ : Wst) (by simp)) nd1 hlt1
      (fun x hx => hnc x (by rw [List.flatMap_cons]; exact List.mem_append_left _ hx)) hn (hts0 hn)
      (hPl (⟨o, sur, hs, ts⟩ : Wst) (by simp))
    have hre1 : s.g.re ≤ gb.re := P.re_le
    have hcd : gb.cond = s.g.cond := by
      have e := congrArg (fun g : Gen TM => g.cond) P.rest; exact e
    have hbo1 : gb.bo = s.g.bo := by
      have e := congrArg (fun g : Gen TM => g.bo) P.rest; exact e
    have hlabs' : (o :: T.map (·.o)).Nodup := hlabs
    have hkT : ∀ t' ∈ T, t'.o ≠ o := fun t' ht' e =>
      (List.nodup_cons.1 hlabs').1 (List.mem_map.2 ⟨t', ht', e⟩)
    obtain ⟨hLS', hok', hso', hbo', hre', hcd', nN, rN, sO, hB, lN, hKp, hFr, hTg, kH, kT, aHT, hT1, hrun⟩ := Walk.law Λ T (s := ⟨gb, s.soft, s.sofp⟩) rest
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
      (fun t' ht' => hPl t' (List.mem_cons_of_mem _ ht'))
    have hbo'' : gb.bo ≤ s'.g.bo := hbo'
    have hre'' : gb.re ≤ s'.g.re := hre'
    have hsub : (Wst.nregs (⟨o, sur, hs, ts⟩ : Wst)).Sublist (flattenNeed sh.ned ++ flattenNeed st.ned) := by
      rcases hh with rfl | ⟨_, rfl⟩ <;> rcases ht with rfl | ⟨_, rfl⟩ <;> simp [Wst.nregs]
    have hreg1 : ∀ x ∈ Wst.nregs (⟨o, sur, hs, ts⟩ : Wst), x < gb.re ∧ (x ∈ flattenNeed sur.ned ∨ s.g.re ≤ x) :=
      fun x hx => hregn x (hsub.subset hx)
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
    have hTg0 : gb.tags = s.g.tags := by
      have e := congrArg (fun g : Gen TM => g.tags) P.rest; exact e
    have hrestK : ∀ t' ∈ T, ∀ b ∈ t'.hs ++ t'.ts, b.1 ≠ o := by
      intro t' ht' b hb
      rcases hB t' ht' b hb with ⟨_, h2, _⟩ | ⟨_, _, _, h2, _⟩
      · rw [h2]; exact hkT t' ht'
      · have h2' : gb.bo ≤ b.1 := h2
        omega
    have hdisK : ∀ (sel : Wst → List (Nat × Sure LS)), (∀ t : Wst, ∀ b ∈ sel t, b ∈ t.hs ++ t.ts) →
        ∀ u ∈ (sel (⟨o, sur, hs, ts⟩ : Wst)).map (·.1), ∀ v ∈ (T.flatMap sel).map (·.1), u ≠ v := by
      intro sel hsel u hu v hv e0
      obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hu
      obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hv
      obtain ⟨t', ht', hb'⟩ := List.mem_flatMap.1 hb
      have h1 : a.1 = o := hbs a (hsel _ a ha)
      exact hrestK t' ht' b (hsel t' b hb') (e0.symm.trans h1)
    refine ⟨(LabSub.of_eq rfl).trans hLS', hok', hso', by omega, by omega, hcd'.trans hcd, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hTg.trans hTg0, ?_, ?_, ?_, ?_, ?_⟩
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
        · exact Or.inr ⟨p, q, h1, by have : gb.bo ≤ b.1 := h2; omega, h3, h4, h5.1,
            h5.2.mono (by show s.g.re ≤ gb.re; omega)⟩
    · show (Wst.labs s (⟨o, sur, hs, ts⟩ : Wst) ++ T.flatMap (Wst.labs s)).Nodup
      have e0 : Wst.labs s (⟨o, sur, hs, ts⟩ : Wst) = [] := by
        unfold Wst.labs
        rw [ite_eq_right (by rw [hn]; simp)]
      rw [e0]; exact lN
    · intro x b hb
      obtain ⟨b', hb', hp'⟩ := hKp x ⟨b.par, at1 o K x ++ b.body, b.fin⟩ (by rw [hunp1 x, hb]; rfl)
      exact ⟨b', hb', hp'⟩
    · intro x hx
      have e1 := hFr x (fun t' ht' => hx t' (List.mem_cons_of_mem _ ht'))
      have ho : x ≠ o := fun e => (hx (⟨o, sur, hs, ts⟩ : Wst) (by simp)).1 e.symm
      rw [e1, hunp1 x]
      cases HoonMap.get (unpM s.g) x with
      | none => rfl
      | some b => simp only [Option.map_some, at1, ite_eq_right ho, List.nil_append]
    · show ((hs ++ T.flatMap Wst.hs).map (·.1)).Nodup
      rw [List.map_append]
      exact List.nodup_append.2 ⟨by rcases hh with rfl | ⟨_, rfl⟩ <;> simp, kH,
        hdisK Wst.hs (fun t b hb => List.mem_append_left _ hb)⟩
    · show ((ts ++ T.flatMap Wst.ts).map (·.1)).Nodup
      rw [List.map_append]
      exact List.nodup_append.2 ⟨by rcases ht with rfl | ⟨_, rfl⟩ <;> simp, kT,
        hdisK Wst.ts (fun t b hb => List.mem_append_right _ hb)⟩
    · intro a ha b hb e0
      have ha' : a ∈ hs ++ T.flatMap Wst.hs := ha
      have hb' : b ∈ ts ++ T.flatMap Wst.ts := hb
      rcases List.mem_append.1 ha' with ha1 | ha1
      · rw [hbs a (List.mem_append_left _ ha1)]; exact hso0
      · rcases List.mem_append.1 hb' with hb1 | hb1
        · rw [e0, hbs b (List.mem_append_right _ hb1)]; exact hso0
        · exact aHT a ha1 b hb1 e0
    · intro t' ht' b hb
      rcases List.mem_cons.1 ht' with rfl | ht'
      · have hbo : b.1 = o := hbs b hb
        refine ⟨?_, ?_, fun hne => (hne hbo).elim⟩
        · rcases List.mem_append.1 hb with hb | hb
          · rcases hh with rfl | ⟨_, rfl⟩
            · rw [List.mem_singleton.1 hb]; exact hl2.1
            · cases hb
          · rcases ht with rfl | ⟨_, rfl⟩
            · rw [List.mem_singleton.1 hb]; exact hl2.2
            · cases hb
        · intro hn
          rcases List.mem_append.1 hb with hb | hb
          · rcases hh with rfl | ⟨_, rfl⟩
            · rw [List.mem_singleton.1 hb]; exact ⟨(hpn hn).1.1, fun hB => ((hpn hn).2 hB).1⟩
            · cases hb
          · rcases ht with rfl | ⟨_, rfl⟩
            · rw [List.mem_singleton.1 hb]; exact ⟨(hpn hn).1.2, fun hB => ((hpn hn).2 hB).2⟩
            · cases hb
      · exact hT1 t' ht' b hb
    · intro σ w o0 xn dn rn fd fr L1 L2 hedit hsf hb hctx hlab hA hS hL2
      obtain ⟨b, hb1, hb2⟩ := hb
      have hctx1 : ∀ q ∈ L1 ++ L2 ++ w.frames, ∀ z ∈ flattenNeed q.sur.ned, z < s.g.re ∧
          z ∉ flattenNeed sur.ned ∧ z ∉ T.flatMap Wst.regs := fun q hq z hz => by
        obtain ⟨h1, h2⟩ := hctx q hq z hz
        rw [List.flatMap_cons] at h2
        exact ⟨h1, fun h => h2 (List.mem_append_left _ h), fun h => h2 (List.mem_append_right _ h)⟩
      have hNo : ∀ q ∈ Wst.news dn rn fd fr (⟨o, sur, hs, ts⟩ : Wst), q.o = o := fun q hq => by
        obtain ⟨b0, hb0, e1, _⟩ := mem_newsW hq
        rw [e1]; exact hbs b0 hb0
      have hNl : labs s (Wst.news dn rn fd fr (⟨o, sur, hs, ts⟩ : Wst)) = [] := labs_nil_of (fun q hq => by rw [hNo q hq]; exact hn)
      have hNr : ∀ q ∈ Wst.news dn rn fd fr (⟨o, sur, hs, ts⟩ : Wst), ∀ z ∈ flattenNeed q.sur.ned,
          z < gb.re ∧ (z ∈ flattenNeed sur.ned ∨ s.g.re ≤ z) := fun q hq z hz => hreg1 z (regs_newsW hq z hz)
      have hlN : labs (⟨gb, s.soft, s.sofp⟩ : GenSf TM) (L1 ++ Wst.news dn rn fd fr (⟨o, sur, hs, ts⟩ : Wst)) = labs s L1 := by
        show labs s (L1 ++ Wst.news dn rn fd fr (⟨o, sur, hs, ts⟩ : Wst)) = labs s L1
        rw [labs_append, hNl, List.append_nil]
      have r2 := hrun w o0 xn dn rn fd fr (L1 ++ Wst.news dn rn fd fr (⟨o, sur, hs, ts⟩ : Wst)) L2 hedit hsf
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
      have r1 := hrun1 w o0 xn dn rn fd fr L1 (T.map (Wst.old F xn fd fr) ++ L2) hedit hsf ⟨b, hb1, hb2⟩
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
      have hre : ReqEq (Wst.news dn rn fd fr (⟨o, sur, hs, ts⟩ : Wst)) [(⟨o, sh, dn, fd⟩ : Req), ⟨o, st, rn, fr⟩] := by
        rcases hh with rfl | ⟨he1, rfl⟩ <;> rcases ht with rfl | ⟨he2, rfl⟩
        · exact ReqEq.refl _
        · exact ReqEq.append (ReqEq.refl [(⟨o, sh, dn, fd⟩ : Req)])
            (ReqEq.drop_nop ⟨o, st, rn, fr⟩ [] (fun m => fillReq_empty m _ _ _ _ he2)).symm
        · exact (ReqEq.drop_nop ⟨o, sh, dn, fd⟩ [⟨o, st, rn, fr⟩] (fun m => fillReq_empty m _ _ _ _ he1)).symm
        · exact ((ReqEq.drop_nop ⟨o, sh, dn, fd⟩ [⟨o, st, rn, fr⟩] (fun m => fillReq_empty m _ _ _ _ he1)).trans
            (ReqEq.drop_nop ⟨o, st, rn, fr⟩ [] (fun m => fillReq_empty m _ _ _ _ he2))).symm
      have hab : labs s [(⟨o, sh, dn, fd⟩ : Req), ⟨o, st, rn, fr⟩] = [] := labs_nil_of (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl | rfl <;> exact hn)
      have eN : RunS (gul := gul) w (⟨gb, s.soft, s.sofp⟩ : GenSf TM) (jmp0 o0)
            ((L1 ++ Wst.news dn rn fd fr (⟨o, sur, hs, ts⟩ : Wst)) ++ (T.map (Wst.old F xn fd fr) ++ L2)) =
          RunS (gul := gul) w (⟨gb, s.soft, s.sofp⟩ : GenSf TM) (jmp0 o0)
            (L1 ++ ([(⟨o, sh, dn, fd⟩ : Req), ⟨o, st, rn, fr⟩] ++ (T.map (Wst.old F xn fd fr) ++ L2))) := by
        refine RunS_reqEq w _ ?_ ?_
        · rw [List.append_assoc]
          exact ReqEq.append (ReqEq.refl L1) (ReqEq.append hre (ReqEq.refl _))
        · show labs s _ = labs s _
          simp only [List.append_assoc, labs_append, hNl, hab]
      have e1 : L1 ++ (List.flatMap (Wst.news dn rn fd fr) ((⟨o, sur, hs, ts⟩ : Wst) :: T) ++ L2) =
          (L1 ++ Wst.news dn rn fd fr (⟨o, sur, hs, ts⟩ : Wst)) ++ (T.flatMap (Wst.news dn rn fd fr) ++ L2) := by simp
      have e3 : L1 ++ (List.map (Wst.old F xn fd fr) ((⟨o, sur, hs, ts⟩ : Wst) :: T) ++ L2) =
          L1 ++ ⟨o, sur, xn, F fd fr sur.ned⟩ :: (T.map (Wst.old F xn fd fr) ++ L2) := by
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
    obtain ⟨hls1, hent, p1, hg1, hok1, hsoft, hcond, hle, hre1, hkeepB, hkeep, hents, hndl, hndr, hregs, htg1, hfr1, hpn1⟩ :=
      Λ.lab step hok hnl nd1 hlt1 hnc1
    have hpp : p = p1 := by rw [hg] at hg1; exact Option.some.inj hg1
    subst hpp
    have hlabs' : (e.o :: T.map (·.o)).Nodup := hlabs
    have hkT : ∀ t' ∈ T, t'.o ≠ e.o := fun t' ht' e0 =>
      (List.nodup_cons.1 hlabs').1 (List.mem_map.2 ⟨t', ht', e0⟩)
    have hTo : ∀ t' ∈ T, t'.o < s.g.bo := fun t' ht' => (hT t' (List.mem_cons_of_mem _ ht')).1
    have hsp1 : ∀ t' ∈ T, HoonMap.get s1.sofp t'.o = HoonMap.get s.sofp t'.o :=
      fun t' ht' => hkeep t'.o (hTo t' ht') (hkT t' ht')
    obtain ⟨hLS', hok', hso', hbo', hre', hcd', nN, rN, sO, hB, lN, hKp, hFr, hTg, kH, kT, aHT, hT1, hrun⟩ := Walk.law Λ T (s := s1) rest hok1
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
      (fun t' ht' o' c hc => hPl t' (List.mem_cons_of_mem _ ht') o' c (by rw [← hsoft]; exact hc))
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
    have hheadK : ∀ b ∈ entKeys bh ++ entKeys bt, s.g.bo ≤ b.1 ∧ b.1 < s1.g.bo := by
      intro b hb
      obtain ⟨b', hb', e1, _⟩ := hkeys b hb
      obtain ⟨h1, h2, _⟩ := hents b' hb'
      rw [← e1]; exact ⟨h1, h2⟩
    have hrestK : ∀ t' ∈ T, ∀ b ∈ t'.hs ++ t'.ts, b.1 < s.g.bo ∨ s1.g.bo ≤ b.1 := by
      intro t' ht' b hb
      rcases hB t' ht' b hb with ⟨_, h2, _⟩ | ⟨_, _, _, h2, _⟩
      · rw [h2]; exact Or.inl (hTo t' ht')
      · exact Or.inr h2
    have hdisK : ∀ (sel : Wst → List (Nat × Sure LS)), (∀ t : Wst, ∀ b ∈ sel t, b ∈ t.hs ++ t.ts) →
        ∀ u ∈ (sel (⟨e.o, e.sure, entKeys bh, entKeys bt⟩ : Wst)).map (·.1), ∀ v ∈ (T.flatMap sel).map (·.1),
          u ≠ v := by
      intro sel hsel u hu v hv e0
      obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hu
      obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hv
      obtain ⟨t', ht', hb'⟩ := List.mem_flatMap.1 hb
      have h1 := hheadK a (hsel _ a ha)
      have h2 := hrestK t' ht' b (hsel t' b hb')
      have e0' : a.1 = b.1 := e0
      omega
    have hndl' : (bh.map (·.o) ++ bt.map (·.o)).Nodup := by rw [← List.map_append]; exact hndl
    have hkm : ∀ (l : List (LazyEnt LS)), (entKeys l).map (·.1) = l.map (·.o) := fun l => by
      unfold entKeys; rw [List.map_map]; rfl
    refine ⟨hls1.trans hLS', hok', hso'.trans hsoft, by omega, by omega, hcd'.trans hcond, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hTg.trans htg1, ?_, ?_, ?_, ?_, ?_⟩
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
      · obtain ⟨b', hb', e1, e2⟩ := hkeys b hb
        obtain ⟨h1, h2, q, hq, hqo⟩ := hents b' hb'
        refine Or.inr ⟨p, q, hg, by rw [← e1]; exact h1, by rw [← e1]; omega, ?_, hqo,
          by rw [← e2]; exact hent p hg b' hb' q hq⟩
        rw [← e1, sO b'.o h2 (fun t'' ht'' => by have := hTo t'' ht''; omega)]; exact hq
      · rcases hB t' ht' b hb with ⟨h1, h2, h3⟩ | ⟨p', q, h1, h2, h3, h4, h5⟩
        · exact Or.inl ⟨by rw [← hsp1 t' ht']; exact h1, h2, h3⟩
        · exact Or.inr ⟨p', q, by rw [← hsp1 t' ht']; exact h1, by omega, h3, h4, h5.1, h5.2.mono (by omega)⟩
    · show (Wst.labs s (⟨e.o, e.sure, entKeys bh, entKeys bt⟩ : Wst) ++ T.flatMap (Wst.labs s)).Nodup
      have e0 : Wst.labs s (⟨e.o, e.sure, entKeys bh, entKeys bt⟩ : Wst) = (bh ++ bt).map (·.o) := by
        unfold Wst.labs
        rw [ite_eq_left hl]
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
      · rw [ite_eq_left hs1] at hv'
        obtain ⟨b2, hb2, rfl⟩ := List.mem_map.1 hv'
        rcases hB t' ht' b2 hb2 with ⟨h3, _, _⟩ | ⟨_, _, _, h4, _, _, _⟩
        · rw [h3] at hs1; cases hs1
        · omega
      · rw [ite_eq_right hs1] at hv'; cases hv'
    · intro x b hb
      obtain ⟨b1, hb1, hp1⟩ := hkeepB x b hb
      obtain ⟨b', hb', hp'⟩ := hKp x b1 hb1
      exact ⟨b', hb', hp'.trans hp1⟩
    · intro x hx
      rw [hFr x (fun t' ht' => ⟨(hx t' (List.mem_cons_of_mem _ ht')).1, fun p' hp' =>
          (hx t' (List.mem_cons_of_mem _ ht')).2 p' (by rw [← hsp1 t' ht']; exact hp')⟩),
        hfr1 x (fun e0 => (hx (⟨e.o, e.sure, entKeys bh, entKeys bt⟩ : Wst) (by simp)).2 p hg e0.symm)]
    · show ((entKeys bh ++ T.flatMap Wst.hs).map (·.1)).Nodup
      rw [List.map_append]
      exact List.nodup_append.2 ⟨by rw [hkm]; exact (List.nodup_append.1 hndl').1, kH,
        hdisK Wst.hs (fun t b hb => List.mem_append_left _ hb)⟩
    · show ((entKeys bt ++ T.flatMap Wst.ts).map (·.1)).Nodup
      rw [List.map_append]
      exact List.nodup_append.2 ⟨by rw [hkm]; exact (List.nodup_append.1 hndl').2.1, kT,
        hdisK Wst.ts (fun t b hb => List.mem_append_right _ hb)⟩
    · intro a ha b hb e0
      have ha' : a ∈ entKeys bh ++ T.flatMap Wst.hs := ha
      have hb' : b ∈ entKeys bt ++ T.flatMap Wst.ts := hb
      rcases List.mem_append.1 ha' with ha1 | ha1
      · rcases List.mem_append.1 hb' with hb1 | hb1
        · exfalso
          refine (List.nodup_append.1 hndl').2.2 a.1 ?_ b.1 ?_ e0
          · rw [← hkm]; exact List.mem_map.2 ⟨a, ha1, rfl⟩
          · rw [← hkm]; exact List.mem_map.2 ⟨b, hb1, rfl⟩
        · exfalso
          obtain ⟨t', ht', hb2⟩ := List.mem_flatMap.1 hb1
          have h1 := hheadK a (List.mem_append_left _ ha1)
          have h2 := hrestK t' ht' b (List.mem_append_right _ hb2)
          omega
      · rcases List.mem_append.1 hb' with hb1 | hb1
        · exfalso
          obtain ⟨t', ht', ha2⟩ := List.mem_flatMap.1 ha1
          have h1 := hheadK b (List.mem_append_right _ hb1)
          have h2 := hrestK t' ht' a (List.mem_append_left _ ha2)
          omega
        · exact aHT a ha1 b hb1 e0
    · intro t' ht' b hb
      rcases List.mem_cons.1 ht' with rfl | ht'
      · obtain ⟨b', hb', _, e2⟩ := hkeys b hb
        rw [← e2]
        exact ⟨laxIn_noLax _ (hpn1 b' hb').1, (hpn1 b' hb').2, fun _ => (hpn1 b' hb').1⟩
      · exact hT1 t' ht' b hb
    · intro σ w o0 xn dn rn fd fr L1 L2 hedit hsf hb hctx hlab hA hS hL2
      obtain ⟨b, hb1, hb2⟩ := hb
      have ho0 : o0 < s.g.bo := unpM_lt hok (by rw [hb1]; rfl)
      have hctx1 : ∀ q ∈ L1 ++ L2 ++ w.frames, ∀ z ∈ flattenNeed q.sur.ned, z < s.g.re ∧
          z ∉ flattenNeed e.sure.ned ∧ z ∉ T.flatMap Wst.regs := fun q hq z hz => by
        obtain ⟨h1, h2⟩ := hctx q hq z hz
        rw [List.flatMap_cons] at h2
        exact ⟨h1, fun h => h2 (List.mem_append_left _ h), fun h => h2 (List.mem_append_right _ h)⟩
      have ePc : Wst.news dn rn fd fr (⟨e.o, e.sure, entKeys bh, entKeys bt⟩ : Wst) = bh.map (fun b => (⟨b.o, b.sure, dn, fd⟩ : Req)) ++
          bt.map (fun b => (⟨b.o, b.sure, rn, fr⟩ : Req)) := by
        unfold Wst.news entKeys
        rw [List.map_map, List.map_map]
        rfl
      have hNo : ∀ q ∈ Wst.news dn rn fd fr (⟨e.o, e.sure, entKeys bh, entKeys bt⟩ : Wst), s.g.bo ≤ q.o ∧ q.o < s1.g.bo ∧
          ∃ q', HoonMap.get s1.sofp q.o = some q' ∧ q'.o = p.o := by
        intro q hq
        obtain ⟨b0, hb0, e1, _⟩ := mem_newsW hq
        obtain ⟨b', hb', e2, _⟩ := hkeys b0 hb0
        rw [e1, ← e2]; exact hents b' hb'
      have hNr : ∀ q ∈ Wst.news dn rn fd fr (⟨e.o, e.sure, entKeys bh, entKeys bt⟩ : Wst), ∀ z ∈ flattenNeed q.sur.ned,
          z < s1.g.re ∧ (z ∈ flattenNeed e.sure.ned ∨ s.g.re ≤ z) := fun q hq z hz => hreg1 z (regs_newsW hq z hz)
      -- the requests in front and behind, against the entry
      have hL1o : ∀ q ∈ L1, q.o < s.g.bo ∧ q.o ≠ e.o := fun q hq => by
        obtain ⟨h1, h2⟩ := hlab q (by simp [hq])
        exact ⟨h1, h2 (⟨e.o, e.sure, entKeys bh, entKeys bt⟩ : Wst) (by simp) hl⟩
      have hRo : ∀ q ∈ (T.map (Wst.old F xn fd fr) ++ L2) ++ w.frames, q.o ≠ e.o ∧ q.o < s.g.bo := by
        intro q hq
        simp only [List.mem_append] at hq
        rcases hq with (hq | hq) | hq
        · obtain ⟨t', ht', rfl⟩ := List.mem_map.1 hq
          exact ⟨hkT t' ht', hTo t' ht'⟩
        · obtain ⟨h1, h2⟩ := hlab q (by simp [hq])
          exact ⟨h2 (⟨e.o, e.sure, entKeys bh, entKeys bt⟩ : Wst) (by simp) hl, h1⟩
        · obtain ⟨h1, h2⟩ := hlab q (by simp [hq])
          exact ⟨h2 (⟨e.o, e.sure, entKeys bh, entKeys bt⟩ : Wst) (by simp) hl, h1⟩
      have keyR : ∀ q ∈ (T.map (Wst.old F xn fd fr) ++ L2) ++ w.frames, (HoonMap.get s.sofp q.o).isSome = true →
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
      have hSE : SoftReqs s (L1 ++ [Wst.old F xn fd fr (⟨e.o, e.sure, entKeys bh, entKeys bt⟩ : Wst)]) := by
        refine hS.append (SoftReqs.one nd1 hlt1 (fun p' c' hp' hc' => (hpc (⟨e.o, e.sure, entKeys bh, entKeys bt⟩ : Wst) (by simp) p' c' hp' hc').2)) ?_ ?_
        · intro a ha b' hb' e0
          rw [List.mem_singleton.1 (mem_labs hb')] at e0
          exact (hL1o a (mem_labs ha)).2 e0
        · intro a ha b' hb' r hr hr'
          rw [List.mem_singleton.1 (mem_labs hb')] at hr'
          exact (hctx1 a (by simp [mem_labs ha]) r hr).2.1 hr'
      have hAE : (L1 ++ [Wst.old F xn fd fr (⟨e.o, e.sure, entKeys bh, entKeys bt⟩ : Wst)]).Pairwise ApartR :=
        List.pairwise_append.2 ⟨hA, List.pairwise_singleton _ _, fun a ha b' hb' r hr hr' => by
          rw [List.mem_singleton.1 hb'] at hr'
          exact (hctx1 a (by simp [ha]) r hr).2.1 hr'⟩
      have p1 : RunS (gul := gul) w s (jmp0 o0) (([Wst.old F xn fd fr (⟨e.o, e.sure, entKeys bh, entKeys bt⟩ : Wst)] ++ L1) ++ (T.map (Wst.old F xn fd fr) ++ L2)) =
          RunS (gul := gul) w s (jmp0 o0) ((L1 ++ [Wst.old F xn fd fr (⟨e.o, e.sure, entKeys bh, entKeys bt⟩ : Wst)]) ++ (T.map (Wst.old F xn fd fr) ++ L2)) :=
        RunS_perm (gul := gul) w hok _ List.perm_append_comm hAE hSE (fun q hq r hr => by
          obtain ⟨k1, k2, k3⟩ := keyR q (mem_labs hq) (labs_some hq) r hr
          refine ⟨k1, fun h => ?_⟩
          rw [labs_append, regsOf_append] at h
          rcases List.mem_append.1 h with h | h
          · exact k3 h
          · obtain ⟨a, ha, hra⟩ := List.mem_flatMap.1 h
            rw [List.mem_singleton.1 (mem_labs ha)] at hra
            exact k2 hra) o0 ho0 hsf
      -- (2) the gate at the soft label
      have g1 := Λ.run w step hok hnl nd1 hlt1 hnc1 (L1 ++ (T.map (Wst.old F xn fd fr) ++ L2))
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
        dn rn xn hedit (F fd fr e.sure.ned) fd fr o0 ho0 hsf
      -- (3) the pieces behind the requests in front, in the state after the gate
      have hSN : SoftReqs s1 (L1 ++ Wst.news dn rn fd fr (⟨e.o, e.sure, entKeys bh, entKeys bt⟩ : Wst)) := by
        refine (hS.of_labs hl1 hre1
          (fun q hq => hkeep q.o (hL1o q (mem_labs hq)).1 (hL1o q (mem_labs hq)).2) hsoft).append ?_ ?_ ?_
        · refine ⟨?_, ?_, fun q hq r hr => (hNr q (mem_labs hq) r hr).1,
            fun q hq p' c' hp' hc' z hz r hr hrz => ?_⟩
          · have hsub : (labs s1 (Wst.news dn rn fd fr (⟨e.o, e.sure, entKeys bh, entKeys bt⟩ : Wst))).Sublist (Wst.news dn rn fd fr (⟨e.o, e.sure, entKeys bh, entKeys bt⟩ : Wst)) := List.filter_sublist
            have eo : (Wst.news dn rn fd fr (⟨e.o, e.sure, entKeys bh, entKeys bt⟩ : Wst)).map (·.o) = (bh ++ bt).map (·.o) := by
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
      have hAN : (L1 ++ Wst.news dn rn fd fr (⟨e.o, e.sure, entKeys bh, entKeys bt⟩ : Wst)).Pairwise ApartR :=
        List.pairwise_append.2 ⟨hA, pairwise_of_nodup (by rw [regsOf_newsW, hnr]; exact hndr),
          fun a ha b' hb' r hr hr' => by
            obtain ⟨h1, h2, _⟩ := hctx1 a (by simp [ha]) r hr
            rcases (hNr b' hb' r hr').2 with h | h
            · exact h2 h
            · omega⟩
      have hTN : ∀ q ∈ labs s1 ((T.map (Wst.old F xn fd fr) ++ L2) ++ w.frames), ∀ r ∈ flattenNeed q.sur.ned,
          r < s1.g.re ∧ r ∉ regsOf (labs s1 (L1 ++ Wst.news dn rn fd fr (⟨e.o, e.sure, entKeys bh, entKeys bt⟩ : Wst))) := by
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
      have p2 : RunS (gul := gul) w s1 (jmp0 o0) ((Wst.news dn rn fd fr (⟨e.o, e.sure, entKeys bh, entKeys bt⟩ : Wst) ++ L1) ++ (T.map (Wst.old F xn fd fr) ++ L2)) =
          RunS (gul := gul) w s1 (jmp0 o0) ((L1 ++ Wst.news dn rn fd fr (⟨e.o, e.sure, entKeys bh, entKeys bt⟩ : Wst)) ++ (T.map (Wst.old F xn fd fr) ++ L2)) :=
        RunS_perm (gul := gul) w hok1 _ List.perm_append_comm hAN hSN hTN o0 (by omega) (by rw [hsoft]; exact hsf)
      -- (4) the rest of the walk
      obtain ⟨b1, hb11, hb12⟩ := hkeepB o0 b hb1
      have r2 := hrun w o0 xn dn rn fd fr (L1 ++ Wst.news dn rn fd fr (⟨e.o, e.sure, entKeys bh, entKeys bt⟩ : Wst)) L2 hedit (by rw [hsoft]; exact hsf) ⟨b1, hb11, hb12.trans hb2⟩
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
      have e1 : L1 ++ (List.flatMap (Wst.news dn rn fd fr) ((⟨e.o, e.sure, entKeys bh, entKeys bt⟩ : Wst) :: T) ++ L2) =
          (L1 ++ Wst.news dn rn fd fr (⟨e.o, e.sure, entKeys bh, entKeys bt⟩ : Wst)) ++ (T.flatMap (Wst.news dn rn fd fr) ++ L2) := by simp
      have e2 : (Wst.news dn rn fd fr (⟨e.o, e.sure, entKeys bh, entKeys bt⟩ : Wst) ++ L1) ++ (T.map (Wst.old F xn fd fr) ++ L2) = (bh.map (fun b => (⟨b.o, b.sure, dn, fd⟩ : Req)) ++
          bt.map (fun b => (⟨b.o, b.sure, rn, fr⟩ : Req))) ++ (L1 ++ (T.map (Wst.old F xn fd fr) ++ L2)) := by
        rw [ePc, List.append_assoc]
      have e3 : L1 ++ (List.map (Wst.old F xn fd fr) ((⟨e.o, e.sure, entKeys bh, entKeys bt⟩ : Wst) :: T) ++ L2) = (L1 ++ [Wst.old F xn fd fr (⟨e.o, e.sure, entKeys bh, entKeys bt⟩ : Wst)]) ++ (T.map (Wst.old F xn fd fr) ++ L2) := by
        simp
      rw [e1, r2, ← p2, e2, g1, e3, ← p1]
      rfl

/-- The laws of the step of `+split`: `split_step`, `softSplit_st`, `softSplit_run`. -/
theorem splitLaw : StepLaw (gul := gul) ⟨splitSure, softSplit⟩ (fun x y z => x = Noun.cell y z) splitForm where
  blk hok hs hlax hnd hlt hnc hto hts hpo := by
    obtain ⟨K, S, _, P, hok1, h1, h2, h3, h4⟩ := split_step (gul := gul) hok hs hlax hnd hlt hnc hto hts hpo
    refine ⟨K, P, hok1, h1, fun z hz => ⟨h2 z hz, S.regs z hz⟩, h3, S.laxH hlax,
      fun hn => ⟨S.noPNN hn, S.noBNN hn⟩, ?_⟩
    rintro σ w o0 _ y z fh ft L1 L2 rfl
    exact h4 w o0 y z fh ft L1 L2
  lab h hok hnl hnd hreg hnc := ⟨softSplit_labSub h, softSplit_entTr h hok.nodrop hnl hnd hreg,
    softSplit_st h hok hnl hnd hreg hnc⟩
  run := by
    intro σ w e s s' bh bt h hok hnl hnd hreg hnc R hRo hRr hrec y z x hx
    subst hx
    exact softSplit_run (gul := gul) w h hok hnl hnd hreg hnc R hRo hRr hrec y z

/-! ## 4. The model's `+split` is such a walk -/

/-- The gate of `+split` at an entry at a soft label is `+soft-split`. -/
theorem splitEntS_soft {e : LazyEnt LS} {s s' : GenSf TM} {b c : List (LazyEnt LS)}
    (h : splitEntS e s = some ((b, c), s')) (hl : (HoonMap.get s.sofp e.o).isSome = true) :
    softSplit e s = some ((b, c), s') := by
  unfold splitEntS at h
  obtain ⟨sof, s1, h1, h⟩ := bind_some h
  have h1' : some (HoonMap.get s.sofp e.o, s) = some (sof, s1) := h1
  obtain ⟨p, hp⟩ := isSome_get hl
  rw [hp] at h1'
  cases h1'
  exact h

/-- **The walk of `+split` over the entries of a need** is a walk `SplW`: at an entry that is no soft label in
the state it is reached in, `+split-sure` at its block, a half that asks nothing left out; at an entry at a soft
label, `+soft-split`.  The halves handed back are the halves of the steps, in the order of the entries. -/
theorem spinSplit_splW : ∀ (es : List (LazyEnt LS)) {s s' : GenSf TM} {hs ts : List (List (LazyEnt LS))},
    spinSplit splitEntS es s = some ((hs, ts), s') →
    ∃ T, SplW s s' T ∧ T.map (fun t => (t.o, t.sur)) = entKeys es ∧
      entKeys hs.flatten = T.flatMap Wst.hs ∧ entKeys ts.flatten = T.flatMap Wst.ts
  | [], s, s', hs, ts, h => by
    have h' : some ((([] : List (List (LazyEnt LS))), ([] : List (List (LazyEnt LS)))), s) = some ((hs, ts), s') := h
    cases h'
    exact ⟨[], Walk.nil _, rfl, rfl, rfl⟩
  | e :: es, s, s', hs, ts, h => by
    have h0 : (splitEntS e >>= fun bc => spinSplit splitEntS es >>= fun r =>
        (pure (bc.1 :: r.1, bc.2 :: r.2) : CMS TM _)) s = some ((hs, ts), s') := h
    obtain ⟨⟨b, c⟩, s1, h1, h⟩ := bind_some h0
    obtain ⟨⟨bs, cs⟩, s2, h2, h⟩ := bind_some h
    have h' : some ((b :: bs, c :: cs), s2) = some ((hs, ts), s') := h
    cases h'
    obtain ⟨T, M, k1, k2, k3⟩ := spinSplit_splW es h2
    cases hsf : HoonMap.get s.sofp e.o with
    | none =>
      obtain ⟨sh, st, g1, hsp, rfl, rfl, rfl⟩ := splitEntS_plain h1 hsf
      refine ⟨⟨e.o, e.sure, if sureEmpty sh then [] else [(e.o, sh)], if sureEmpty st then [] else [(e.o, st)]⟩ :: T,
        Walk.blk hsf hsp ?_ ?_ M, ?_, ?_, ?_⟩
      · cases hse : sureEmpty sh
        · exact Or.inl rfl
        · exact Or.inr ⟨rfl, rfl⟩
      · cases hse : sureEmpty st
        · exact Or.inl rfl
        · exact Or.inr ⟨rfl, rfl⟩
      · show (e.o, e.sure) :: T.map (fun t => (t.o, t.sur)) = (e.o, e.sure) :: entKeys es
        rw [k1]
      · show entKeys (entIf e.o e.way sh ++ bs.flatten) = _
        rw [entKeys_entIf, k2]; rfl
      · show entKeys (entIf e.o e.way st ++ cs.flatten) = _
        rw [entKeys_entIf, k3]; rfl
    | some p =>
      have hl : (HoonMap.get s.sofp e.o).isSome = true := by rw [hsf]; rfl
      refine ⟨⟨e.o, e.sure, entKeys b, entKeys c⟩ :: T, Walk.lab hl (splitEntS_soft h1 hl) M, ?_, ?_, ?_⟩
      · show (e.o, e.sure) :: T.map (fun t => (t.o, t.sur)) = (e.o, e.sure) :: entKeys es
        rw [k1]
      · show entKeys (b ++ bs.flatten) = entKeys b ++ T.flatMap Wst.hs
        rw [← k2]; unfold entKeys; rw [List.map_append]
      · show entKeys (c ++ cs.flatten) = entKeys c ++ T.flatMap Wst.ts
        rw [← k3]; unfold entKeys; rw [List.map_append]

/-- **`+split`** of any need: a new block that hops to the `then` of the `next`, the split of
the sure need at it, and a walk over the entries. -/
theorem splitLS_splW {s s' : GenSf TM} {nex : NextL LS} {hed tel : Lazy LS} {o : Nat}
    (h : splitLS nex s = some ((hed, tel, o), s')) (hok : StOK s) :
    o = s.g.bo ∧ ∃ T, SplW (hopS s nex.th) s'
        ((⟨s.g.bo, nex.laz.sure, [(s.g.bo, hed.sure)], [(s.g.bo, tel.sure)]⟩ : Wst) :: T) ∧
      T.map (fun t => (t.o, t.sur)) = entKeys nex.laz.ents ∧
      entKeys hed.ents = T.flatMap Wst.hs ∧ entKeys tel.ents = T.flatMap Wst.ts := by
  have hn : HoonMap.get (hopS s nex.th).sofp s.g.bo = none := hok.sofp_none (Nat.le_refl _)
  unfold splitLS at h
  obtain ⟨o1, s1, he, h⟩ := bind_some h
  rw [emit_eq s _ hok.nodrop] at he
  cases he
  obtain ⟨⟨hd, tl⟩, s2, hl, h⟩ := bind_some h
  have h' : some ((hd, tl, s.g.bo), s2) = some ((hed, tel, o), s') := h
  cases h'
  unfold splitLoopS at hl
  obtain ⟨⟨sh, st⟩, s3, h1, hl⟩ := bind_some hl
  obtain ⟨g1, hg, rfl⟩ := liftS_some h1
  have hl : (if nex.laz.ents.isEmpty = true then
        (pure ((⟨sh, []⟩ : Lazy LS), (⟨st, []⟩ : Lazy LS)) : CMS TM (Lazy LS × Lazy LS))
      else (spinSplit splitEntS nex.laz.ents >>= fun r =>
        (pure ((⟨sh, r.1.flatten⟩ : Lazy LS), (⟨st, r.2.flatten⟩ : Lazy LS)) : CMS TM _)))
      (⟨g1, s.soft, s.sofp⟩ : GenSf TM) = some ((hed, tel), s') := hl
  by_cases hE : nex.laz.ents.isEmpty = true
  · rw [ite_eq_left hE] at hl
    have hl' : some (((⟨sh, []⟩ : Lazy LS), (⟨st, []⟩ : Lazy LS)),
        (⟨g1, s.soft, s.sofp⟩ : GenSf TM)) = some ((hed, tel), s') := hl
    cases hl'
    have he0 : nex.laz.ents = [] := List.isEmpty_iff.1 hE
    exact ⟨rfl, [], Walk.blk hn hg (Or.inl rfl) (Or.inl rfl) (Walk.nil _), by rw [he0]; rfl, rfl, rfl⟩
  · rw [ite_eq_right hE] at hl
    have hl2 : (spinSplit splitEntS nex.laz.ents >>= fun r =>
        (pure ((⟨sh, r.1.flatten⟩ : Lazy LS), (⟨st, r.2.flatten⟩ : Lazy LS)) : CMS TM _))
        (⟨g1, s.soft, s.sofp⟩ : GenSf TM) = some ((hed, tel), s') := hl
    obtain ⟨⟨hs, ts⟩, s4, h2, hl⟩ := bind_some hl2
    have hl' : some (((⟨sh, hs.flatten⟩ : Lazy LS), (⟨st, ts.flatten⟩ : Lazy LS)), s4) = some ((hed, tel), s') := hl
    cases hl'
    obtain ⟨T, M, k1, k2, k3⟩ := spinSplit_splW nex.laz.ents h2
    exact ⟨rfl, T, Walk.blk hn hg (Or.inl rfl) (Or.inl rfl) M, k1, k2, k3⟩

/-! ## 5. (SPLIT) for a need with entries at soft labels -/

/-- A step as a split of `RunSplit`, for the form. -/
def Wst.spt (t : Wst) : Spt := ⟨t.o, t.sur, t.sur, t.sur⟩

theorem labsU_eq (s : GenSf TM) (L : List Req) :
    labsU s L = (L.map unform).filter (fun u => (HoonMap.get s.sofp u.1).isSome) := by
  unfold labsU labs
  rw [List.filter_map]
  rfl

theorem labs_flatMap {α : Type} (s : GenSf TM) (f : α → List Req) : ∀ L : List α,
    labs s (L.flatMap f) = L.flatMap (fun a => labs s (f a))
  | [] => rfl
  | a :: L => by rw [List.flatMap_cons, labs_append, labs_flatMap s f L]; rfl

theorem regsOf_flatMap {α : Type} (f : α → List Req) : ∀ L : List α,
    regsOf (L.flatMap f) = L.flatMap (fun a => regsOf (f a))
  | [] => rfl
  | a :: L => by rw [List.flatMap_cons, regsOf_append, regsOf_flatMap f L]; rfl

theorem perm_regsOf {L L' : List Req} (h : L.Perm L') : (regsOf L).Perm (regsOf L') := by
  induction h with
  | nil => exact List.Perm.refl _
  | @cons a l1 l2 _ ih =>
    show (flattenNeed a.sur.ned ++ regsOf l1).Perm (flattenNeed a.sur.ned ++ regsOf l2)
    exact List.Perm.append_left _ ih
  | swap a b l =>
    show (flattenNeed b.sur.ned ++ (flattenNeed a.sur.ned ++ regsOf l)).Perm
      (flattenNeed a.sur.ned ++ (flattenNeed b.sur.ned ++ regsOf l))
    rw [← List.append_assoc, ← List.append_assoc]
    exact List.Perm.append_right _ List.perm_append_comm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

set_option maxHeartbeats 6400000 in
/-- **(SPLIT), the law of `+split`** **for any need of the class (PIECE)**: entries at blocks
and at soft labels.  The state after is well formed with the same soft calls; the registers of the two needs
handed back are new or those of the need, none twice; an old label that is no entry of the need is as it was;
an entry of a half is at the block of an entry of the need that is no soft label, or at a new label of the call
of an entry at a soft label.  Every old block stays with its parameters, the new block has none; the open code
of an old block that is no block of an entry, and no block of the bond of the call of an entry, is as it was; the
tags are as they were.  The run of the new code from the new block under the needs of the halves about
`x` and `y` is the run of the old code from the target of the `next` under the need about `[x y]`, when no
entry of a rider and no request of a frame is at a soft label of the need (`LabApart`). -/
theorem split_runS {s s' : GenSf TM} {nex : NextL LS} {hed tel : Lazy LS} {o : Nat}
    (h : splitLS nex s = some ((hed, tel, o), s')) (hok : StOK s) (G : GoalN s nex.laz nex.th)
    (hlax : laxOK nex.laz = true) (hkeys : KeysOK nex.laz) (hSP : SoftPiece s nex.laz) :
    LabSub s s' ∧
    StOK s' ∧ s'.soft = s.soft ∧ o = s.g.bo ∧ s.g.bo < s'.g.bo ∧ s.g.re ≤ s'.g.re ∧ s'.g.cond = s.g.cond ∧
    (∀ x ∈ lazyRegs hed ++ lazyRegs tel, x < s'.g.re ∧ (s.g.re ≤ x ∨ x ∈ lazyRegs nex.laz)) ∧
    (lazyRegs hed ++ lazyRegs tel).Nodup ∧
    (∀ l, l < s.g.bo → (∀ q ∈ entries (A 0) nex.laz whole, q.o ≠ l) →
      HoonMap.get s'.sofp l = HoonMap.get s.sofp l) ∧
    (∀ q ∈ entries (A 0) hed whole ++ entries (A 0) tel whole, ∃ e ∈ entries (A 0) nex.laz whole,
      (HoonMap.get s.sofp e.o = none ∧ q.o = e.o ∧ HoonMap.get s'.sofp q.o = none ∧
        ∀ r ∈ flattenNeed q.sur.ned, s.g.re ≤ r ∨ r ∈ flattenNeed e.sur.ned) ∨
      ∃ p p', HoonMap.get s.sofp e.o = some p ∧ s.g.bo < q.o ∧ q.o < s'.g.bo ∧
        HoonMap.get s'.sofp q.o = some p' ∧ p'.o = p.o ∧ noLax q.sur.ned = true ∧
        (∀ r ∈ flattenNeed q.sur.ned, s.g.re ≤ r ∨ r ∈ flattenNeed e.sur.ned) ∧
        EntTr s.g.re p e.sur.ned p' q.sur.ned) ∧
    (∀ x b, HoonMap.get (unpM s.g) x = some b → ∃ b', HoonMap.get (unpM s'.g) x = some b' ∧ b'.par = b.par) ∧
    (∃ b, HoonMap.get (unpM s'.g) o = some b ∧ b.par = []) ∧
    (∀ x, x < s.g.bo → (∀ q ∈ entries (A 0) nex.laz whole, q.o ≠ x) → ¬ SoftBlk s nex.laz x →
      HoonMap.get (unpM s'.g) x = HoonMap.get (unpM s.g) x) ∧
    s'.g.tags = s.g.tags ∧ KeysOK hed ∧ KeysOK tel ∧
    (∀ q ∈ entries (A 0) hed whole, ∀ e ∈ entries (A 0) tel whole, q.o = e.o →
      HoonMap.get s'.sofp q.o = none) ∧
    laxOK hed = true ∧ laxOK tel = true ∧
    (NormA nex.laz → (NormA hed ∧ NormA tel) ∧ (NormB nex.laz → NormB hed ∧ NormB tel)) ∧
    ∀ (fh ft : Form), ∃ f', ∀ {σ : Type} (w : World σ) (x y : Noun) (rs : List Rider),
      WOld w s (nex.laz :: rs.map (·.1)) → NeedsOK s (rs.map (·.1)) →
      RidersApart ((nex.laz, A 0, whole) :: rs) → LabApart s nex.laz (ridersE rs ++ w.frames) →
      RunS (gul := gul) w s' (jmp0 o) (riders o ((hed, x, fh) :: (tel, y, ft) :: rs)) =
        RunS (gul := gul) w s nex.th (riders nex.th.there ((nex.laz, Noun.cell x y, f') :: rs)) := by
  obtain ⟨rfl, T, M, k1, k2, k3⟩ := splitLS_splW h hok
  clear h
  obtain ⟨bt, hbt, hpar⟩ := G.th_blk
  have ht : nex.th.there < s.g.bo := unpM_lt hok (by rw [hbt]; rfl)
  have hok1 : StOK (hopS s nex.th) :=
    StOK_emit hok _ (by simp [finTargets]; exact ht) (by simp [Opt.blockDefs])
      (by simp [Opt.finRegs, Opt.jmpRegs, G.th_args]) (by simp [finTargets]; exact G.th_soft)
  obtain ⟨lx0, lxe⟩ := laxOK_iff.1 hlax
  have hTk : ∀ t ∈ T, ∃ e ∈ nex.laz.ents, e.o = t.o ∧ e.sure = t.sur := fun t ht => by
    have hm : (t.o, t.sur) ∈ entKeys nex.laz.ents := by rw [← k1]; exact List.mem_map.2 ⟨t, ht, rfl⟩
    obtain ⟨e, he, hee⟩ := List.mem_map.1 hm
    exact ⟨e, he, congrArg Prod.fst hee, congrArg Prod.snd hee⟩
  have hTq : ∀ t ∈ T, (⟨t.o, t.sur, A 0, whole⟩ : Req) ∈ entries (A 0) nex.laz whole := fun t ht => by
    obtain ⟨e, he, h1, h2⟩ := hTk t ht
    rw [← h1, ← h2]; exact List.mem_map.2 ⟨e, he, rfl⟩
  have hTr : ((⟨s.g.bo, nex.laz.sure, [(s.g.bo, hed.sure)], [(s.g.bo, tel.sure)]⟩ : Wst) :: T).flatMap Wst.regs = lazyRegs nex.laz := by
    rw [lazyRegs_eq, entries_keys, ← k1, List.flatMap_cons]
    congr 1
    unfold regsOf
    rw [List.map_map, List.flatMap_map]
    rfl
  have hTlt : ∀ t ∈ T, t.o < s.g.bo := fun t ht => EntAt.lt hok (G.ent _ (hTq t ht))
  have hbo_no : HoonMap.get s.sofp s.g.bo = none := hok.sofp_none (Nat.le_refl _)
  have hTT : ∀ t ∈ ((⟨s.g.bo, nex.laz.sure, [(s.g.bo, hed.sure)], [(s.g.bo, tel.sure)]⟩ : Wst) :: T), t.o < (hopS s nex.th).g.bo ∧
      (HoonMap.get (hopS s nex.th).sofp t.o = none → HoonMap.get (hopS s nex.th).soft t.o = none) := by
    intro t ht
    rcases List.mem_cons.1 ht with rfl | ht
    · exact ⟨Nat.lt_succ_self _, fun _ => hok.soft_none (Nat.le_refl _)⟩
    · refine ⟨Nat.lt_succ_of_lt (hTlt t ht), fun hno => ?_⟩
      rcases G.ent _ (hTq t ht) with ⟨_, hs⟩ | hs
      · exact hs
      · have hs' : (HoonMap.get s.sofp t.o).isSome = true := hs
        have hno' : HoonMap.get s.sofp t.o = none := hno
        rw [hno'] at hs'; cases hs'
  have hlabsT : (((⟨s.g.bo, nex.laz.sure, [(s.g.bo, hed.sure)], [(s.g.bo, tel.sure)]⟩ : Wst) :: T).map (·.o)).Nodup := by
    have e1 : T.map (·.o) = (entries (A 0) nex.laz whole).map (·.o) := by
      rw [entries_keys, ← k1, List.map_map, List.map_map]; rfl
    show (s.g.bo :: T.map (·.o)).Nodup
    refine List.nodup_cons.2 ⟨fun hm => ?_, by rw [e1]; exact hkeys⟩
    obtain ⟨t, ht, e⟩ := List.mem_map.1 hm
    have := hTlt t ht
    have e' : t.o = s.g.bo := e
    omega
  obtain ⟨_, hok', hso', hbo', hre', hcd', nN, rN, sO, hB, lN, hKp, hFr, hTg, kH, kT, aHT, hT1, hrun⟩ :=
    Walk.law (splitLaw (gul := gul)) ((⟨s.g.bo, nex.laz.sure, [(s.g.bo, hed.sure)], [(s.g.bo, tel.sure)]⟩ : Wst) :: T) (s := hopS s nex.th) M hok1
    (fun t ht => by
      rcases List.mem_cons.1 ht with rfl | ht
      · exact lx0
      · obtain ⟨e, he, _, hes⟩ := hTk t ht
        rw [← hes]; exact lxe e he)
    (by rw [hTr]; exact G.nodup)
    (fun x hx => G.regs x (by rw [← hTr]; exact hx))
    (fun x hx => G.ncond x (by rw [← hTr]; exact hx))
    hTT hlabsT
    (fun t ht p c hp hc => by
      rcases List.mem_cons.1 ht with rfl | ht
      · have hp' : HoonMap.get s.sofp s.g.bo = some p := hp
        rw [hbo_no] at hp'; cases hp'
      · exact hSP _ (hTq t ht) p hp c hc)
    (fun t ht o' c hc => by
      rcases List.mem_cons.1 ht with rfl | ht
      · have h3 := hok.plain_lt (o := o') (c := c) hc
        have h4 := hok.last_lt (o := o') (c := c) hc
        show c.plain ≠ s.g.bo ∧ c.last ≠ s.g.bo
        omega
      · exact ⟨(G.own.ent _ (hTq t ht) o' c hc).2.1.symm, (G.own.ent _ (hTq t ht) o' c hc).1.symm⟩)
  have hbo1 : s.g.bo + 1 ≤ s'.g.bo := hbo'
  have hre1 : s.g.re ≤ s'.g.re := hre'
  have hso1 : s'.soft = s.soft := hso'
  have hcd1 : s'.g.cond = s.g.cond := hcd'
  have hEntH : ∀ (v : Noun) (f : Form), entries v hed f =
      T.flatMap (fun t => t.hs.map (fun b => (⟨b.1, b.2, v, f⟩ : Req))) := by
    intro v f; rw [entries_keys, k2, List.map_flatMap]
  have hEntT : ∀ (v : Noun) (f : Form), entries v tel f =
      T.flatMap (fun t => t.ts.map (fun b => (⟨b.1, b.2, v, f⟩ : Req))) := by
    intro v f; rw [entries_keys, k3, List.map_flatMap]
  have hperm : ∀ (x y : Noun) (fh ft : Form), (about x s.g.bo hed fh ++ about y s.g.bo tel ft).Perm
      (((⟨s.g.bo, nex.laz.sure, [(s.g.bo, hed.sure)], [(s.g.bo, tel.sure)]⟩ : Wst) :: T).flatMap (Wst.news x y fh ft)) := by
    intro x y fh ft
    rw [about_eq, about_eq, hEntH, hEntT, List.flatMap_cons]
    exact List.Perm.cons _ (List.perm_middle.trans (List.Perm.cons _ (perm_flatMap_append _ _ T)))
  have hNR : ∀ (x y : Noun) (fh ft : Form), regsOf (((⟨s.g.bo, nex.laz.sure, [(s.g.bo, hed.sure)], [(s.g.bo, tel.sure)]⟩ : Wst) :: T).flatMap (Wst.news x y fh ft)) =
      ((⟨s.g.bo, nex.laz.sure, [(s.g.bo, hed.sure)], [(s.g.bo, tel.sure)]⟩ : Wst) :: T).flatMap Wst.nregs := by
    intro x y fh ft
    rw [regsOf_flatMap]
    exact flatMap_congr_mem (fun t _ => regsOf_newsW x y fh ft t)
  have hPerm : (lazyRegs hed ++ lazyRegs tel).Perm (((⟨s.g.bo, nex.laz.sure, [(s.g.bo, hed.sure)], [(s.g.bo, tel.sure)]⟩ : Wst) :: T).flatMap Wst.nregs) := by
    rw [← hNR (A 0) (A 0) whole whole, ← regsOf_about (A 0) s.g.bo hed whole,
      ← regsOf_about (A 0) s.g.bo tel whole, ← regsOf_append]
    exact perm_regsOf (hperm (A 0) (A 0) whole whole)
  have hregs : ∀ x ∈ lazyRegs hed ++ lazyRegs tel, x < s'.g.re ∧ (s.g.re ≤ x ∨ x ∈ lazyRegs nex.laz) :=
    fun x hx => by
      obtain ⟨t, ht, hxt⟩ := List.mem_flatMap.1 (hPerm.mem_iff.1 hx)
      obtain ⟨h1, h2⟩ := rN t ht x hxt
      exact ⟨h1, h2.imp_right (fun h3 => by rw [← hTr]; exact List.mem_flatMap.2 ⟨t, ht, h3⟩)⟩
  have hP1 : ∀ l, l < s.g.bo → (∀ q ∈ entries (A 0) nex.laz whole, q.o ≠ l) →
      HoonMap.get s'.sofp l = HoonMap.get s.sofp l := fun l hl hne =>
    sO l (Nat.lt_succ_of_lt hl) (fun t ht e => by
      rcases List.mem_cons.1 ht with rfl | ht
      · have e' : s.g.bo = l := e
        omega
      · exact hne _ (hTq t ht) e)
  have hH : ∀ q ∈ entries (A 0) hed whole ++ entries (A 0) tel whole,
      ∃ t ∈ T, ∃ b ∈ t.hs ++ t.ts, q.o = b.1 ∧ q.sur = b.2 := by
    intro q hq
    rcases List.mem_append.1 hq with hq | hq
    · rw [hEntH] at hq
      obtain ⟨t, ht, hq⟩ := List.mem_flatMap.1 hq
      obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hq
      exact ⟨t, ht, b, List.mem_append_left _ hb, rfl, rfl⟩
    · rw [hEntT] at hq
      obtain ⟨t, ht, hq⟩ := List.mem_flatMap.1 hq
      obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hq
      exact ⟨t, ht, b, List.mem_append_right _ hb, rfl, rfl⟩
  have hkmE : ∀ (X : Lazy LS), X.ents.map (fun e => e.o) = (entKeys X.ents).map (·.1) := fun X => by
    unfold entKeys; rw [List.map_map]; rfl
  have hKh : KeysOK hed := by
    rw [keysOK_iff, hkmE, k2]
    have h0 : (([(s.g.bo, hed.sure)] ++ T.flatMap Wst.hs).map (·.1)).Nodup := kH
    rw [List.map_append] at h0
    exact (List.nodup_append.1 h0).2.1
  have hKt : KeysOK tel := by
    rw [keysOK_iff, hkmE, k3]
    have h0 : (([(s.g.bo, tel.sure)] ++ T.flatMap Wst.ts).map (·.1)).Nodup := kT
    rw [List.map_append] at h0
    exact (List.nodup_append.1 h0).2.1
  have hApart : ∀ q ∈ entries (A 0) hed whole, ∀ e ∈ entries (A 0) tel whole, q.o = e.o →
      HoonMap.get s'.sofp q.o = none := by
    intro q hq e he e0
    rw [hEntH] at hq; rw [hEntT] at he
    obtain ⟨t1, ht1, hq1⟩ := List.mem_flatMap.1 hq
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hq1
    obtain ⟨t2, ht2, he1⟩ := List.mem_flatMap.1 he
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 he1
    exact aHT a (List.mem_flatMap.2 ⟨t1, List.mem_cons_of_mem _ ht1, ha⟩) b
      (List.mem_flatMap.2 ⟨t2, List.mem_cons_of_mem _ ht2, hb⟩) e0
  have hT1h : ∀ e ∈ hed.ents, ∃ t ∈ T, (e.o, e.sure) ∈ t.hs := fun e he => by
    have hm : (e.o, e.sure) ∈ entKeys hed.ents := List.mem_map.2 ⟨e, he, rfl⟩
    rw [k2] at hm
    exact List.mem_flatMap.1 hm
  have hT1t : ∀ e ∈ tel.ents, ∃ t ∈ T, (e.o, e.sure) ∈ t.ts := fun e he => by
    have hm : (e.o, e.sure) ∈ entKeys tel.ents := List.mem_map.2 ⟨e, he, rfl⟩
    rw [k3] at hm
    exact List.mem_flatMap.1 hm
  have h0h := hT1 (⟨s.g.bo, nex.laz.sure, [(s.g.bo, hed.sure)], [(s.g.bo, tel.sure)]⟩ : Wst) List.mem_cons_self (s.g.bo, hed.sure) (List.mem_append_left _ (List.mem_singleton_self _))
  have h0t := hT1 (⟨s.g.bo, nex.laz.sure, [(s.g.bo, hed.sure)], [(s.g.bo, tel.sure)]⟩ : Wst) List.mem_cons_self (s.g.bo, tel.sure) (List.mem_append_right _ (List.mem_singleton_self _))
  have hLh : laxOK hed = true := laxOK_iff.2 ⟨h0h.1, fun e he => by
    obtain ⟨t, ht, hm⟩ := hT1h e he
    exact (hT1 t (List.mem_cons_of_mem _ ht) (e.o, e.sure) (List.mem_append_left _ hm)).1⟩
  have hLt : laxOK tel = true := laxOK_iff.2 ⟨h0t.1, fun e he => by
    obtain ⟨t, ht, hm⟩ := hT1t e he
    exact (hT1 t (List.mem_cons_of_mem _ ht) (e.o, e.sure) (List.mem_append_right _ hm)).1⟩
  have hNrm : NormA nex.laz → (NormA hed ∧ NormA tel) ∧ (NormB nex.laz → NormB hed ∧ NormB tel) := by
    intro hn
    have hTn : ∀ t ∈ T, NoPNN t.sur.ned := fun t ht => by
      obtain ⟨e, he, _, hes⟩ := hTk t ht
      rw [← hes]; exact hn.2 ⟨e.o, e.sure, A 0, whole⟩ (List.mem_map.2 ⟨e, he, rfl⟩)
    refine ⟨⟨⟨(h0h.2.1 hn.1).1, normE_iff.2 (fun e he => ?_)⟩, ⟨(h0t.2.1 hn.1).1, normE_iff.2 (fun e he => ?_)⟩⟩,
      fun hB => ?_⟩
    · obtain ⟨t, ht, hm⟩ := hT1h e he
      exact ((hT1 t (List.mem_cons_of_mem _ ht) (e.o, e.sure) (List.mem_append_left _ hm)).2.1 (hTn t ht)).1
    · obtain ⟨t, ht, hm⟩ := hT1t e he
      exact ((hT1 t (List.mem_cons_of_mem _ ht) (e.o, e.sure) (List.mem_append_right _ hm)).2.1 (hTn t ht)).1
    · have hTb : ∀ t ∈ T, NoBNN t.sur.ned := fun t ht => by
        obtain ⟨e, he, _, hes⟩ := hTk t ht
        rw [← hes]; exact hB.2 e he
      refine ⟨⟨(h0h.2.1 hn.1).2 hB.1, fun e he => ?_⟩, ⟨(h0t.2.1 hn.1).2 hB.1, fun e he => ?_⟩⟩
      · obtain ⟨t, ht, hm⟩ := hT1h e he
        exact ((hT1 t (List.mem_cons_of_mem _ ht) (e.o, e.sure) (List.mem_append_left _ hm)).2.1 (hTn t ht)).2
          (hTb t ht)
      · obtain ⟨t, ht, hm⟩ := hT1t e he
        exact ((hT1 t (List.mem_cons_of_mem _ ht) (e.o, e.sure) (List.mem_append_right _ hm)).2.1 (hTn t ht)).2
          (hTb t ht)
  have U1 : ∀ x, HoonMap.get (unpM (hopS s nex.th).g) x =
      if x = s.g.bo then some (renBlob (unproxy s.g.cond) ⟨[], [], Termin.hop nex.th⟩)
      else HoonMap.get (unpM s.g) x := get_unpM_emitS s _
  refine ⟨(LabSub.of_eq rfl).trans M.labSub, hok', hso1, rfl, hbo1, hre1, hcd1, hregs, hPerm.nodup_iff.2 nN, hP1, ?_, ?_, ?_, ?_, hTg, hKh, hKt, hApart, hLh, hLt, hNrm, ?_⟩
  · intro q hq
    obtain ⟨t, ht, b, hb, e1, e2⟩ := hH q hq
    refine ⟨_, hTq t ht, ?_⟩
    rcases hB t (List.mem_cons_of_mem _ ht) b hb with ⟨h1, h2, h3⟩ | ⟨p, p', h1, h2, h3, h4, h5, hT5⟩
    · exact Or.inl ⟨h1, by rw [e1]; exact h2, by rw [e1]; exact h3, fun r hr => by
        rw [e2] at hr
        exact (rN t (List.mem_cons_of_mem _ ht) r (List.mem_flatMap.2 ⟨b, hb, hr⟩)).2⟩
    · refine Or.inr ⟨p, p', h1, by rw [e1]; exact h2, by rw [e1]; exact h3, by rw [e1]; exact h4, h5, ?_, ?_,
        by rw [e2]; exact hT5⟩
      · rw [e2]
        refine (hT1 t (List.mem_cons_of_mem _ ht) b hb).2.2 (fun hbt => ?_)
        have h2' : s.g.bo + 1 ≤ b.1 := h2
        have := hTlt t ht
        omega
      · intro r hr
        rw [e2] at hr
        exact (rN t (List.mem_cons_of_mem _ ht) r (List.mem_flatMap.2 ⟨b, hb, hr⟩)).2
  · intro x b hb
    have hx := unpM_lt hok (by rw [hb]; rfl)
    exact hKp x b (by rw [U1, ite_eq_right (Nat.ne_of_lt hx)]; exact hb)
  · obtain ⟨b', hb', hp'⟩ := hKp s.g.bo _ (by rw [U1, ite_eq_left rfl])
    exact ⟨b', hb', hp'⟩
  · intro x hx hne hnS
    rw [hFr x (fun t ht => by
      rcases List.mem_cons.1 ht with rfl | ht
      · refine ⟨fun e => by have e' : s.g.bo = x := e; omega, fun p hp => ?_⟩
        have hp' : HoonMap.get s.sofp s.g.bo = some p := hp
        rw [hbo_no] at hp'; cases hp'
      · exact ⟨hne _ (hTq t ht), fun p hp e => hnS ⟨_, hTq t ht, p, hp, Or.inl e⟩⟩), U1,
      ite_eq_right (Nat.ne_of_lt hx)]
  · intro fh ft
    refine ⟨splitFormL fh ft (((⟨s.g.bo, nex.laz.sure, [(s.g.bo, hed.sure)], [(s.g.bo, tel.sure)]⟩ : Wst) :: T).map Wst.spt), ?_⟩
    intro σ w x y rs hW hN' hRA hLA
    generalize hFd : splitFormL fh ft (((⟨s.g.bo, nex.laz.sure, [(s.g.bo, hed.sure)], [(s.g.bo, tel.sure)]⟩ : Wst) :: T).map Wst.spt) = F
    have hRA' : RidersApart ((nex.laz, Noun.cell x y, F) :: rs) :=
      (ridersApart_iff ((nex.laz, Noun.cell x y, F) :: rs)).2
        ((ridersApart_iff ((nex.laz, A 0, whole) :: rs)).1 hRA)
    have bF : ∀ q ∈ w.frames, q.o < s.g.bo := fun q hq => (hW.frames q hq).1
    have hE : ∀ q ∈ ridersE ((nex.laz, Noun.cell x y, F) :: rs), q.o < s.g.bo := by
      intro q hq
      rw [ridersE_cons] at hq
      rcases List.mem_append.1 hq with h | h
      · obtain ⟨q', hq', ho, _⟩ := entries_o h
        rw [← ho]; exact EntAt.lt hok (G.ent q' hq')
      · exact hN'.ridersE_lt hok q h
    rw [← hop_law hok nex.th G.th_args ⟨bt, hbt, hpar⟩ w _ hRA' hE bF]
    have hctx : ∀ q ∈ [] ++ riders s.g.bo rs ++ w.frames, ∀ z ∈ flattenNeed q.sur.ned,
        z < s.g.re ∧ z ∉ ((⟨s.g.bo, nex.laz.sure, [(s.g.bo, hed.sure)], [(s.g.bo, tel.sure)]⟩ : Wst) :: T).flatMap Wst.regs := by
      intro q hq z hz
      rw [hTr]
      rw [List.nil_append] at hq
      rcases List.mem_append.1 hq with hq | hq
      · obtain ⟨r, hr, hreg⟩ := riders_regs hq
        have hzr := hreg z hz
        exact ⟨(hN' r.1 (List.mem_map.2 ⟨r, hr, rfl⟩)).1 z hzr,
          fun hzl => (List.pairwise_cons.1 hRA).1 r hr z hzl hzr⟩
      · obtain ⟨_, h2⟩ := hW.frames q hq
        obtain ⟨h3, h4⟩ := h2 z hz
        exact ⟨h3, h4 nex.laz (by simp)⟩
    have key : ∀ t ∈ ((⟨s.g.bo, nex.laz.sure, [(s.g.bo, hed.sure)], [(s.g.bo, tel.sure)]⟩ : Wst) :: T), (HoonMap.get s.sofp t.o).isSome = true → t ∈ T := by
      intro t ht hs
      rcases List.mem_cons.1 ht with rfl | ht
      · have hs' : (HoonMap.get s.sofp s.g.bo).isSome = true := hs
        rw [hbo_no] at hs'; cases hs'
      · exact ht
    have hlab5 : ∀ q ∈ [] ++ riders s.g.bo rs ++ w.frames, q.o < (hopS s nex.th).g.bo ∧
        ∀ t ∈ ((⟨s.g.bo, nex.laz.sure, [(s.g.bo, hed.sure)], [(s.g.bo, tel.sure)]⟩ : Wst) :: T), (HoonMap.get (hopS s nex.th).sofp t.o).isSome = true → q.o ≠ t.o := by
      intro q hq
      rw [List.nil_append] at hq
      have hEf : q.o = s.g.bo ∨ q ∈ ridersE rs ++ w.frames := by
        rcases List.mem_append.1 hq with hq | hq
        · rcases mem_riders hq with h | h
          · exact Or.inl h
          · exact Or.inr (List.mem_append_left _ h)
        · exact Or.inr (List.mem_append_right _ hq)
      rcases hEf with h | h
      · refine ⟨by rw [h]; exact Nat.lt_succ_self _, fun t ht hs e => ?_⟩
        have := hTlt t (key t ht hs)
        omega
      · refine ⟨?_, fun t ht hs e => hLA _ (hTq t (key t ht hs)) hs q h e⟩
        rcases List.mem_append.1 h with h | h
        · exact Nat.lt_succ_of_lt (hN'.ridersE_lt hok q h)
        · exact Nat.lt_succ_of_lt (bF q h)
    have r := hrun w s.g.bo _ x y fh ft [] (riders s.g.bo rs) rfl (hok.soft_none (Nat.le_refl _))
      ⟨_, by rw [U1, ite_eq_left rfl], rfl⟩ hctx hlab5 List.Pairwise.nil (SoftReqs.nil _)
      (fun q _ r _ h => by simp [labs, regsOf] at h)
    rw [List.nil_append, List.nil_append] at r
    -- the side of the need
    have eR : RunS (gul := gul) w (hopS s nex.th) (jmp0 s.g.bo)
          (((⟨s.g.bo, nex.laz.sure, [(s.g.bo, hed.sure)], [(s.g.bo, tel.sure)]⟩ : Wst) :: T).map (Wst.old splitForm (Noun.cell x y) fh ft) ++ riders s.g.bo rs) =
        RunS (gul := gul) w (emitS s ⟨[], [], Termin.hop nex.th⟩) (jmp0 s.g.bo)
          (riders s.g.bo ((nex.laz, Noun.cell x y, F) :: rs)) := by
      have e0 : ((⟨s.g.bo, nex.laz.sure, [(s.g.bo, hed.sure)], [(s.g.bo, tel.sure)]⟩ : Wst) :: T).map (Wst.old splitForm (Noun.cell x y) fh ft) = (((⟨s.g.bo, nex.laz.sure, [(s.g.bo, hed.sure)], [(s.g.bo, tel.sure)]⟩ : Wst) :: T).map Wst.spt).map
          (fun t => (⟨t.o, t.sur, Noun.cell x y, splitForm fh ft t.sur.ned⟩ : Req)) := by
        rw [List.map_map]; rfl
      have e1 : about (Noun.cell x y) s.g.bo nex.laz F = (((⟨s.g.bo, nex.laz.sure, [(s.g.bo, hed.sure)], [(s.g.bo, tel.sure)]⟩ : Wst) :: T).map Wst.spt).map
          (fun t => (⟨t.o, t.sur, Noun.cell x y, F⟩ : Req)) := by
        rw [about_eq, entries_keys, ← k1]
        simp only [List.map_map]
        rfl
      have hndS : ((((⟨s.g.bo, nex.laz.sure, [(s.g.bo, hed.sure)], [(s.g.bo, tel.sure)]⟩ : Wst) :: T).map Wst.spt).flatMap Spt.regs).Nodup := by
        rw [List.flatMap_map]
        exact (by rw [hTr]; exact G.nodup : (((⟨s.g.bo, nex.laz.sure, [(s.g.bo, hed.sure)], [(s.g.bo, tel.sure)]⟩ : Wst) :: T).flatMap Wst.regs).Nodup)
      rw [riders_cons, e0, e1]
      refine RunS_reqEqU w _ (ReqEq.append ?_ (ReqEq.refl _)) ?_
      · subst hFd
        exact reqEq_forms _ _ _ _ (splitFormL_in fh ft _ hndS)
      · rw [labsU_append, labsU_append]
        congr 1
        rw [labsU_eq, labsU_eq]
        simp only [List.map_map]
        rfl
    -- the side of the halves
    have hlabB : ∀ t ∈ ((⟨s.g.bo, nex.laz.sure, [(s.g.bo, hed.sure)], [(s.g.bo, tel.sure)]⟩ : Wst) :: T), labs s' (Wst.news x y fh ft t) =
        if (HoonMap.get s.sofp t.o).isSome = true then Wst.news x y fh ft t else [] := by
      intro t ht
      by_cases hs : (HoonMap.get s.sofp t.o).isSome = true
      · rw [ite_eq_left hs]
        unfold labs
        refine List.filter_eq_self.2 (fun q hq => ?_)
        obtain ⟨b, hb, e1, _⟩ := mem_newsW hq
        rcases hB t ht b hb with ⟨h1, _, _⟩ | ⟨_, p', _, _, _, h4, _⟩
        · have h1' : HoonMap.get s.sofp t.o = none := h1
          rw [h1'] at hs; cases hs
        · rw [e1, h4]; rfl
      · rw [ite_eq_right hs]
        refine labs_nil_of (fun q hq => ?_)
        obtain ⟨b, hb, e1, _⟩ := mem_newsW hq
        rcases hB t ht b hb with ⟨_, _, h3⟩ | ⟨p, _, h1, _⟩
        · rw [e1]; exact h3
        · exfalso; apply hs
          have h1' : HoonMap.get s.sofp t.o = some p := h1
          rw [h1']; rfl
    have hlabsB : (labs s' (((⟨s.g.bo, nex.laz.sure, [(s.g.bo, hed.sure)], [(s.g.bo, tel.sure)]⟩ : Wst) :: T).flatMap (Wst.news x y fh ft))).map (·.o) =
        ((⟨s.g.bo, nex.laz.sure, [(s.g.bo, hed.sure)], [(s.g.bo, tel.sure)]⟩ : Wst) :: T).flatMap (Wst.labs (hopS s nex.th)) := by
      rw [labs_flatMap, List.map_flatMap]
      refine flatMap_congr_mem (fun t ht => ?_)
      rw [hlabB t ht]
      show _ = if (HoonMap.get s.sofp t.o).isSome = true then (t.hs ++ t.ts).map (·.1) else []
      by_cases hs : (HoonMap.get s.sofp t.o).isSome = true
      · rw [ite_eq_left hs, ite_eq_left hs]
        unfold Wst.news
        rw [List.map_append, List.map_append, List.map_map, List.map_map]
        rfl
      · rw [ite_eq_right hs, ite_eq_right hs]; rfl
    have hSB : SoftReqs s' (((⟨s.g.bo, nex.laz.sure, [(s.g.bo, hed.sure)], [(s.g.bo, tel.sure)]⟩ : Wst) :: T).flatMap (Wst.news x y fh ft)) := by
      refine ⟨by rw [hlabsB]; exact lN,
        (sublist_regsOf List.filter_sublist).nodup (by rw [hNR]; exact nN), ?_, ?_⟩
      · intro q hq r hr
        obtain ⟨t, ht, hqt⟩ := List.mem_flatMap.1 (mem_labs hq)
        exact (rN t ht r (regs_newsW hqt r hr)).1
      · intro q hq p c hp hc z hz r hr hrz
        obtain ⟨t, ht, hqt⟩ := List.mem_flatMap.1 (mem_labs hq)
        obtain ⟨b, hb, e1, _⟩ := mem_newsW hqt
        rcases hB t ht b hb with ⟨_, _, h3⟩ | ⟨p0, p', h1, _, _, h4, h5, _⟩
        · rw [e1, h3] at hp; cases hp
        · rw [e1, h4] at hp
          cases hp
          rw [hso1, h5] at hc
          have h1' : HoonMap.get s.sofp t.o = some p0 := h1
          rcases (rN t ht r (regs_newsW hqt r hr)).2 with h | h
          · have := (hok.soft.req p0.o c hc z hz).2 r hrz
            have h' : s.g.re ≤ r := h
            omega
          · exact (hSP _ (hTq t (key t ht (by rw [h1']; rfl))) p0 h1' c hc).2 z hz r h hrz
    have hTB : ∀ q ∈ labs s' (riders s.g.bo rs ++ w.frames), ∀ r ∈ flattenNeed q.sur.ned,
        r < s'.g.re ∧ r ∉ regsOf (labs s' (((⟨s.g.bo, nex.laz.sure, [(s.g.bo, hed.sure)], [(s.g.bo, tel.sure)]⟩ : Wst) :: T).flatMap (Wst.news x y fh ft))) := by
      intro q hq r hr
      obtain ⟨h1, h2⟩ := hctx q (by rw [List.nil_append]; exact mem_labs hq) r hr
      refine ⟨by omega, fun h => ?_⟩
      obtain ⟨a, ha, hra⟩ := List.mem_flatMap.1 h
      obtain ⟨t, ht, hat⟩ := List.mem_flatMap.1 (mem_labs ha)
      rcases (rN t ht r (regs_newsW hat r hra)).2 with h3 | h3
      · have h3' : s.g.re ≤ r := h3
        omega
      · exact h2 (List.mem_flatMap.2 ⟨t, ht, h3⟩)
    have eL : RunS (gul := gul) w s' (jmp0 s.g.bo) (riders s.g.bo ((hed, x, fh) :: (tel, y, ft) :: rs)) =
        RunS (gul := gul) w s' (jmp0 s.g.bo) (((⟨s.g.bo, nex.laz.sure, [(s.g.bo, hed.sure)], [(s.g.bo, tel.sure)]⟩ : Wst) :: T).flatMap (Wst.news x y fh ft) ++ riders s.g.bo rs) := by
      rw [riders_cons, riders_cons, ← List.append_assoc]
      exact RunS_perm (gul := gul) w hok' _ (hperm x y fh ft) (pairwise_of_nodup (by rw [hNR]; exact nN)) hSB hTB
        s.g.bo hbo1 (by rw [hso1]; exact hok.soft_none (Nat.le_refl _))
    rw [eL, r]
    exact eR

/-! ## (JUMPS) of `+split` -/

/-- A walk of `+split` keeps the terminators. -/
theorem SplW.finKeep {s s' : GenSf TM} {T : List Wst} (M : SplW s s' T) : FinKeep s.g.blocks s'.g.blocks := by
  induction M with
  | nil s => exact FinKeep.refl _
  | blk hn step hh ht rest ih => exact (FK.splitSure _ _ _ _ _ step).trans ih
  | lab hl step rest ih => exact (softSplit_fk step).trans ih

/-- **(JUMPS) of `+split`**: the new block hops to the target of the need, and every other block keeps its
terminator; the soft calls are as they were (`hso`, from `split_runS`). -/
theorem split_jmps {s s' : GenSf TM} {nex : NextL LS} {hed tel : Lazy LS} {o : Nat}
    (h : splitLS nex s = some ((hed, tel, o), s')) (hok : StOK s) (hso : s'.soft = s.soft) :
    Jmps s s' (fun t => t = nex.th.there) := by
  obtain ⟨_, T, M, _⟩ := splitLS_splW h hok
  intro t ht hn hj
  have j1 : NoJmp (hopS s nex.th) t := hj.emit ⟨[], [], Termin.hop nex.th⟩ (by simp [finTargets]; exact hn)
  exact j1.finKeep M.finKeep hso

/-- **(EPI-DOM) of `+split`** (the counterpart of `split_jmps`); `keep` and `hnew` are conjuncts of `split_runS`. -/
theorem split_ej {s s' : GenSf TM} {nex : NextL LS} {hed tel : Lazy LS} {o : Nat}
    (h : splitLS nex s = some ((hed, tel, o), s')) (hok : StOK s) (hso : s'.soft = s.soft)
    (hth : nex.th.there < s.g.bo)
    (keep : ∀ x b, HoonMap.get (unpM s.g) x = some b →
      ∃ b', HoonMap.get (unpM s'.g) x = some b' ∧ b'.par = b.par)
    (hnew : ∃ b, HoonMap.get (unpM s'.g) s.g.bo = some b ∧ b.par = []) :
    EJ s.g.bo s s' (fun t => t = nex.th.there) := by
  obtain ⟨_, T, M, _⟩ := splitLS_splW h hok
  exact EJ.hopFin hok nex.th hth M.finKeep.fin hso keep hnew

/-- (TH-NOJMP) of `+split`: a label that is not the target of the need is a jump target only if it was one. -/
theorem split_noJmp {s s' : GenSf TM} {nex : NextL LS} {hed tel : Lazy LS} {o : Nat}
    (h : splitLS nex s = some ((hed, tel, o), s')) (hok : StOK s) (hso : s'.soft = s.soft) {t : Nat}
    (hj : NoJmp s t) (ht : t ≠ nex.th.there) : NoJmp s' t := by
  obtain ⟨_, T, M, _⟩ := splitLS_splW h hok
  have j1 : NoJmp (hopS s nex.th) t := hj.emit ⟨[], [], Termin.hop nex.th⟩ (fun hm => ht (List.mem_singleton.1 hm))
  exact j1.finKeep M.finKeep hso

/-- **A walk of `+split` puts ops in front without a `%hed` / `%tal`**, which write registers
of the needs or new ones: for the field `cel` of `BlkShape`. -/
theorem SplW.frontD {D : Nat → Prop} {s s' : GenSf TM} {T : List Wst} (M : SplW s s' T) :
    (∀ x ∈ T.flatMap Wst.regs, D x) → (∀ x, s.g.re ≤ x → D x) → FrontD D s.g s'.g := by
  induction M with
  | nil s => exact fun _ _ => FrontD.refl D _
  | blk hn step hh ht rest ih =>
    intro hT hD
    have f1 := frontD_splitSure (D := D) step
      (fun x hx => hT x (by rw [List.flatMap_cons]; exact List.mem_append_left _ hx)) hD
    exact f1.trans (ih (fun x hx => hT x (by rw [List.flatMap_cons]; exact List.mem_append_right _ hx))
      (fun x hx => hD x (Nat.le_trans f1.2.1 hx)))
  | lab hl step rest ih =>
    intro hT hD
    have f1 := softSplit_frontD (D := D) step
      (fun x hx => hT x (by rw [List.flatMap_cons]; exact List.mem_append_left _ hx)) hD
    exact f1.trans (ih (fun x hx => hT x (by rw [List.flatMap_cons]; exact List.mem_append_right _ hx))
      (fun x hx => hD x (Nat.le_trans f1.2.1 hx)))

/-! ### (K), (M), (G) across `+split` and `+into`

The walks put ops without a `%hed` / `%tal` in front of blocks (`FrontD`).  (K) follows at once.  For (M) the ops must
stand in front of guarded blocks only: a block that is not guarded (a block of `+mono-try-call`) is no block of an
entry of the need ((G)) and, with no soft call open, no block of a bond, so the frame of the walk says that its open
code is as it was, and an op in front would make it longer. -/

/-- **(K) across ops put in front without a split.** -/
theorem FrontD.celKeep {D : Nat → Prop} {s s' : GenSf TM} (hf : FrontD D s.g s'.g) : CelKeep s s' :=
  CelKeep.step fun o b' _ hg => by
    rcases Option.eq_none_or_eq_some (HoonMap.get s.g.blocks o) with h0 | ⟨b0, h0⟩
    · rw [(hf.2.2 o).1 h0] at hg; cases hg
    · obtain ⟨K, e, hK⟩ := (hf.2.2 o).2 b0 h0
      rw [e] at hg
      cases hg
      exact Or.inr ⟨K, b0, h0, rfl, OpsCel.of_noSplit (fun p hp => (hK p hp).1)⟩

/-- **(M) across ops put in front without a split**, when the open code of a block that is not guarded is as it
was. -/
theorem FrontD.monoC {D : Nat → Prop} {s s' : GenSf TM} (h : MonoC s) (hf : FrontD D s.g s'.g)
    (hfr : ∀ x b, HoonMap.get s.g.blocks x = some b → ¬ OpsCel b.body →
      HoonMap.get (unpM s'.g) x = HoonMap.get (unpM s.g) x) : MonoC s' := by
  obtain ⟨ec, _, hb⟩ := hf
  refine h.stepE ec fun o b' hg => ?_
  rcases Option.eq_none_or_eq_some (HoonMap.get s.g.blocks o) with h0 | ⟨b0, h0⟩
  · rw [(hb o).1 h0] at hg; cases hg
  · obtain ⟨K, e, hK⟩ := (hb o).2 b0 h0
    rw [e] at hg
    cases hg
    by_cases hc : OpsCel b0.body
    · exact Or.inr ⟨(OpsCel.of_noSplit (fun p hp => (hK p hp).1)).append hc, Or.inl ⟨o, b0, h0, rfl⟩⟩
    · left
      have hu := hfr o b0 h0 hc
      rw [get_unpM, get_unpM, e, h0, ec] at hu
      have hu' := Option.some.inj hu
      have hl : ((renBlob (unproxy s.g.cond) ⟨b0.par, K ++ b0.body, b0.fin⟩).body).length =
          ((renBlob (unproxy s.g.cond) b0).body).length := by rw [hu']
      have hl' : (K ++ b0.body).length = b0.body.length := by
        simpa only [renBlob, List.length_map] using hl
      rw [List.length_append] at hl'
      have hK0 : K = [] := List.eq_nil_of_length_eq_zero (by omega)
      rw [h0, hK0]
      rfl

/-- **(M) behind the hop block and the walk of `+split` or of `+into`**, from the frame of the walk. -/
theorem frontHop_monoC {D : Nat → Prop} {s s' : GenSf TM} {laz : Lazy LS} {th : Jmp} (hok : StOK s)
    (h1 : BlkShape (hopS s th)) (hf : FrontD D (hopS s th).g s'.g)
    (hso : s'.soft = s.soft) (hG : CelG s laz th)
    (hfr : ∀ x, x < s.g.bo → (∀ q ∈ entries (A 0) laz whole, q.o ≠ x) → ¬ SoftBlk s laz x →
      HoonMap.get (unpM s'.g) x = HoonMap.get (unpM s.g) x)
    (hs : ∀ t, HoonMap.get s'.soft t = none) : MonoC s' := by
  have hs0 : ∀ t, HoonMap.get s.soft t = none := fun t => by rw [← hso]; exact hs t
  refine FrontD.monoC (h1.monoC hs0) hf (fun x b hb hc => ?_)
  have hb' : HoonMap.get (RunSpec.emitS s ⟨[], [], Termin.hop th⟩).g.blocks x = some b := hb
  simp only [RunSpec.emitS, HoonMap.get_put] at hb'
  split at hb'
  · cases hb'; exact absurd opsCel_nil hc
  · have hx : x < s.g.bo := (hok.lab x b hb').1
    have U := get_unpM_emitS s (⟨[], [], Termin.hop th⟩ : Blob) x
    rw [ite_eq_right (Nat.ne_of_lt hx)] at U
    refine (hfr x hx (fun q hq e => hc (hG.entC q hq b (by rw [e]; exact hb'))) ?_).trans U.symm
    rintro ⟨q, hq, p, hp, _⟩
    have := hok.sofp q.o p hp
    rw [hs0 p.o] at this
    cases this

/-- **(K) behind the hop block and the walk**, and the hop block stays guarded. -/
theorem frontHop_celKeep {D : Nat → Prop} {s s' : GenSf TM} {th : Jmp}
    (hf : FrontD D (hopS s th).g s'.g) : CelKeep s s' ∧ CelLab s' s.g.bo :=
  ⟨(CelKeep.emitS s ⟨[], [], Termin.hop th⟩).trans (FrontD.celKeep (s := hopS s th) hf) (Nat.le_succ _),
    FrontD.celKeep (s := hopS s th) hf _ (Nat.lt_succ_self _)
      (CelLab.emitS_new s (b := ⟨[], [], Termin.hop th⟩) opsCel_nil)⟩

/-- **(PAR-KEEP) across ops put in front**: every block keeps its parameters. -/
theorem FrontD.parKeep {D : Nat → Prop} {s s' : GenSf TM} (hf : FrontD D s.g s'.g) : ParKeep s s' :=
  ParKeep.step fun o b' _ hg => by
    rcases Option.eq_none_or_eq_some (HoonMap.get s.g.blocks o) with h0 | ⟨b0, h0⟩
    · rw [(hf.2.2 o).1 h0] at hg; cases hg
    · obtain ⟨K, e, _⟩ := (hf.2.2 o).2 b0 h0
      rw [e] at hg
      cases hg
      exact Or.inr ⟨b0, h0, rfl⟩

/-- **(PAR-KEEP) behind the hop block and the walk**. -/
theorem frontHop_parKeep {D : Nat → Prop} {s s' : GenSf TM} {th : Jmp}
    (hf : FrontD D (hopS s th).g s'.g) : ParKeep s s' :=
  (ParKeep.emitS s ⟨[], [], Termin.hop th⟩).trans (FrontD.parKeep (s := hopS s th) hf) (Nat.le_succ _)

/-- **(G) of a half that `+split` or `+into` hands back**: the hop block, and an entry at the block of an old
entry or at a new soft label. -/
theorem celG_ofFront {s s' : GenSf TM} {laz X : Lazy LS} {th : Jmp} (hok : StOK s) (ok' : StOK s')
    (G : GoalN s laz th) (hK : CelKeep s s') (hPK : ParKeep s s') (ho : CelLab s' s.g.bo)
    (ent : ∀ q ∈ entries (A 0) X whole, ∃ e ∈ entries (A 0) laz whole,
      (HoonMap.get s.sofp e.o = none ∧ q.o = e.o ∧ HoonMap.get s'.sofp q.o = none) ∨
      ∃ p p', HoonMap.get s.sofp e.o = some p ∧ s.g.bo < q.o ∧ q.o < s'.g.bo ∧
        HoonMap.get s'.sofp q.o = some p' ∧ p'.o = p.o) : CelG s' X (jmp0 s.g.bo) :=
  ⟨ho, fun q hq => by
    obtain ⟨e, he, h | ⟨p, p', _, _, _, hp', _⟩⟩ := ent q hq
    · rw [h.2.1]; exact hK _ ((G.ent e he).lt hok) (G.cel.entC e he)
    · exact CelLab.of_sofp ok' (by rw [hp']; rfl), fun q hq => by
    obtain ⟨e, he, h | ⟨p, p', _, _, _, hp', _⟩⟩ := ent q hq
    · rw [h.2.1]; exact hPK _ ((G.ent e he).lt hok) (G.cel.entP e he)
    · exact NoPar.of_sofp ok' (by rw [hp']; rfl)⟩

/-- **(BLK-SHAPE) of `+split`**: the new block hops without arguments to the target of the need, which is no block
with parameters, and every other block keeps its parameters and its terminator.  (M) from (G) of the goal and the
frame of the walk. -/
theorem split_shape {s s' : GenSf TM} {nex : NextL LS} {hed tel : Lazy LS} {o : Nat}
    (h : splitLS nex s = some ((hed, tel, o), s')) (hok : StOK s) (hth : nex.th.there < s.g.bo)
    (ha : nex.th.args = []) (hb : NoPar s nex.th.there) (hS : BlkShape s)
    (hnc : ∀ x ∈ lazyRegs nex.laz, HoonMap.get s.g.cond x = none)
    (hso : s'.soft = s.soft) (hG : CelG s nex.laz nex.th)
    (hfr : ∀ x, x < s.g.bo → (∀ q ∈ entries (A 0) nex.laz whole, q.o ≠ x) → ¬ SoftBlk s nex.laz x →
      HoonMap.get (unpM s'.g) x = HoonMap.get (unpM s.g) x) (hO : RawOnceB s') : BlkShape s' := by
  obtain ⟨_, T, M, k1, _, _⟩ := splitLS_splW h hok
  have h1 : BlkShape (hopS s nex.th) := hS.emitHop hok.toLab [] ha hth hb hG.thC
  have hTr : ((⟨s.g.bo, nex.laz.sure, [(s.g.bo, hed.sure)], [(s.g.bo, tel.sure)]⟩ : Wst) :: T).flatMap Wst.regs =
      lazyRegs nex.laz := by
    rw [lazyRegs_eq, entries_keys, ← k1, List.flatMap_cons]
    congr 1
    unfold regsOf
    rw [List.map_map, List.flatMap_map]
    rfl
  exact h1.keep M.finKeep.pf (FrontD.blkCel h1.cel (M.frontD (fun x hx => hnc x (by rw [← hTr]; exact hx))
    (fun x hx => cond_none_of_ge hok hx)))
    (frontHop_monoC hok h1 (M.frontD (D := fun _ => True) (fun _ _ => trivial) (fun _ _ => trivial)) hso hG hfr)
    hO

/-- **(K) of `+split`**, and the block that it hands back is guarded. -/
theorem split_celKeep {s s' : GenSf TM} {nex : NextL LS} {hed tel : Lazy LS} {o : Nat}
    (h : splitLS nex s = some ((hed, tel, o), s')) (hok : StOK s) : CelKeep s s' ∧ CelLab s' s.g.bo := by
  obtain ⟨_, T, M, _⟩ := splitLS_splW h hok
  exact frontHop_celKeep (M.frontD (D := fun _ => True) (fun _ _ => trivial) (fun _ _ => trivial))

/-- **(PAR-KEEP) of `+split`**. -/
theorem split_parKeep {s s' : GenSf TM} {nex : NextL LS} {hed tel : Lazy LS} {o : Nat}
    (h : splitLS nex s = some ((hed, tel, o), s')) (hok : StOK s) : ParKeep s s' := by
  obtain ⟨_, T, M, _⟩ := splitLS_splW h hok
  exact frontHop_parKeep (M.frontD (D := fun _ => True) (fun _ _ => trivial) (fun _ _ => trivial))

/-- **(FRONT) of `+split`**: in the open code every old block keeps its parameters and its terminator and gets ops
only in front (`FinKeep`). -/
theorem split_front {s s' : GenSf TM} {nex : NextL LS} {hed tel : Lazy LS} {o : Nat}
    (h : splitLS nex s = some ((hed, tel, o), s')) (hok : StOK s) (hcd : s'.g.cond = s.g.cond) :
    ∀ x b, HoonMap.get (unpM s.g) x = some b →
      ∃ K, HoonMap.get (unpM s'.g) x = some ⟨b.par, K ++ b.body, b.fin⟩ := by
  intro x b hb
  obtain ⟨_, T, M, _⟩ := splitLS_splW h hok
  have hx : x < s.g.bo := unpM_lt hok (by rw [hb]; rfl)
  have U := get_unpM_emitS s (⟨[], [], Termin.hop nex.th⟩ : Blob) x
  rw [ite_eq_right (Nat.ne_of_lt hx)] at U
  exact M.finKeep.front (s := hopS s nex.th) hcd x b (U.trans hb)

/-! ## (DEFS) and (ONCE) of `+split` -/

/-- A register of the need that `+must` gives is one of the need or new. -/
theorem MustN.nregs {N : Nat} {h nh : Need} {hr : Nat} (M : MustN N h hr nh) :
    ∀ z ∈ flattenNeed nh, z ∈ flattenNeed h ∨ N ≤ z := by
  intro z hz
  cases M with
  | both _ h1 t1 => exact Or.inl hz
  | this _ => exact Or.inl hz
  | pair p q _ hw =>
    simp only [flattenNeed, List.mem_cons] at hz ⊢
    rcases hz with hz | hz
    · rw [hz]; exact Or.inr hw
    · exact Or.inl hz
  | none _ hw =>
    simp only [flattenNeed, List.mem_cons, List.not_mem_nil, or_false] at hz
    rw [hz]; exact Or.inr hw

/-- The op of `+split-need` on a need with no `%lax` defines a register of the need, none of the halves. -/
theorem SplitN.dfs {N : Nat} {ned nh nt : Need} {K : List Pole} (S : SplitN N ned nh nt K)
    (hnd : (flattenNeed ned).Nodup) (hreg : ∀ r ∈ flattenNeed ned, r < N) :
    ∀ p ∈ K, ∀ d, Opt.aliasDst p = some d → d ∈ flattenNeed ned ∧ d ∉ flattenNeed nh ++ flattenNeed nt := by
  intro p hp d hd
  cases S with
  | pair _ _ => cases hp
  | none => cases hp
  | this r h t hh ht hne =>
    rw [List.mem_singleton.1 hp] at hd
    have e : d = r := by simpa [Opt.aliasDst] using hd.symm
    rw [e]
    have hr := hreg r (by simp [flattenNeed])
    refine ⟨by simp [flattenNeed], fun hm => ?_⟩
    simp only [flattenNeed, List.mem_append, List.mem_singleton] at hm
    omega
  | both r h t hr tr nh' nt' mh mt =>
    rw [List.mem_singleton.1 hp] at hd
    have e : d = r := by simpa [Opt.aliasDst] using hd.symm
    rw [e]
    have hnd' : (r :: (flattenNeed h ++ flattenNeed t)).Nodup := hnd
    have hr1 := (List.nodup_cons.1 hnd').1
    have hrr := hreg r (by simp [flattenNeed])
    refine ⟨by simp [flattenNeed], fun hm => ?_⟩
    rcases List.mem_append.1 hm with hm | hm
    · rcases mh.nregs r hm with h1 | h1
      · exact hr1 (List.mem_append_left _ h1)
      · omega
    · rcases mt.nregs r hm with h1 | h1
      · exact hr1 (List.mem_append_right _ h1)
      · omega

set_option maxHeartbeats 800000 in
/-- **(DEFS) of `+soft-split`**: a register that nothing writes is written by nothing after, when it is no
register of the need of the entry or is a register of a piece. -/
theorem softSplit_nodef {e : LazyEnt LS} {s s' : GenSf TM} {bh bt : List (LazyEnt LS)}
    (h : softSplit e s = some ((bh, bt), s')) (hok : StOK s) (hnl : noLax e.sure.ned = true)
    (hnd : (flattenNeed e.sure.ned).Nodup) (hreg : ∀ r ∈ flattenNeed e.sure.ned, r < s.g.re)
    (hnc : ∀ r ∈ flattenNeed e.sure.ned, HoonMap.get s.g.cond r = none) {x : Nat} (hN : NoDef s x)
    (hx : x ∈ flattenNeed e.sure.ned → x ∈ (bh ++ bt).flatMap fun b => flattenNeed b.sure.ned) :
    NoDef s' x := by
  haveI : Formalization.SkaModel.Comp.LibAt Formalization.SkaModel.Comp.libRow := ⟨⟩
  obtain ⟨p, sh, st, g1, K, hg, hl, hs, ⟨s3, e3, e4⟩, S, hprep, hnd', hregs, hK, nl1, nl2, hcut⟩ :=
    softSplit_gate h hok.nodrop hnl hnd hreg
  obtain ⟨hok', hsoft, hgg, hle, hgone, hkeep, hnew, hents, hndl⟩ := softSplit_ok hok hg hprep hK S.pure e3 e4
    (descend_sub (p.node, p.pre) 0) (descend_sub (p.node, p.pre) 1)
    (descend_apart (p.node, p.pre) (Sub.refl _) (Sub.refl _))
  have hunp1 : unpM s'.g = unpM g1 := by rw [hgg]; rfl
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
  have hu := unpM_prep hprep (fun z q hq y hy => by
      by_cases hz : z = p.o
      · rw [ite_eq_left hz] at hq
        rcases S.opRegs q hq y hy with h1 | h1
        · exact hnc y h1
        · rcases (hregs y h1).2 with h2 | h2
          · exact hnc y h2
          · exact cond_none_of_ge hok h2
      · rw [ite_eq_right hz] at hq; cases hq)
  refine hN.prepU hsoft (fun z => if z = p.o then K else []) (fun o' => by rw [hunp1]; exact hu o')
    (fun o' q hq d hd e' => ?_)
  have hqK : q ∈ K := by
    by_cases hz : o' = p.o
    · rw [ite_eq_left hz] at hq; exact hq
    · rw [ite_eq_right hz] at hq; cases hq
  obtain ⟨h1, h2⟩ := S.dfs hnd hreg q hqK d hd
  rw [e'] at h1 h2
  obtain ⟨b, hb, hxb⟩ := List.mem_flatMap.1 (hx h1)
  rcases List.mem_append.1 hb with hb | hb
  · rw [hsh b hb] at hxb; exact h2 (List.mem_append_left _ hxb)
  · rw [hst b hb] at hxb; exact h2 (List.mem_append_right _ hxb)

set_option maxHeartbeats 1600000 in
/-- **(DEFS) of a walk of `+split`**: a register of a half is new or a register of its need; and a register
that nothing writes is written by nothing after the walk, when it is no register of the needs or is a register
of the halves. -/
theorem SplW.nodef : ∀ (T : List Wst) {s s' : GenSf TM}, SplW s s' T → StOK s →
    (T.flatMap Wst.regs).Nodup → (∀ x ∈ T.flatMap Wst.regs, x < s.g.re) →
    (∀ x ∈ T.flatMap Wst.regs, HoonMap.get s.g.cond x = none) →
    (∀ t ∈ T, t.o < s.g.bo) → (T.map (·.o)).Nodup →
    (∀ t ∈ T, (HoonMap.get s.sofp t.o).isSome = true → noLax t.sur.ned = true) →
    (∀ t ∈ T, ∀ o' c, HoonMap.get s.soft o' = some c → c.plain ≠ t.o ∧ c.last ≠ t.o) →
    (∀ t ∈ T, HoonMap.get s.soft t.o = none) →
    (∀ t ∈ T, ∀ z ∈ t.nregs, s.g.re ≤ z ∨ z ∈ t.regs) ∧
    ∀ x, (x ∈ T.flatMap Wst.regs → x ∈ T.flatMap Wst.nregs) → NoDef s x → NoDef s' x
  | [], s, s', M, hok, _, _, _, _, _, _, _, _ => by
    cases M
    exact ⟨fun t ht => (by cases ht), fun x _ h => h⟩
  | t :: T, s, s', M, hok, hnd, hlt, hnc, hT, hlabs, hpc, hPl, hNb => by
    have hnd' : (t.regs ++ T.flatMap Wst.regs).Nodup := hnd
    obtain ⟨nd1, nd2, nd3⟩ := List.nodup_append.1 hnd'
    have hlt1 : ∀ x ∈ t.regs, x < s.g.re := fun x hx =>
      hlt x (by rw [List.flatMap_cons]; exact List.mem_append_left _ hx)
    have hlt2 : ∀ x ∈ T.flatMap Wst.regs, x < s.g.re := fun x hx =>
      hlt x (by rw [List.flatMap_cons]; exact List.mem_append_right _ hx)
    have hnc1 : ∀ x ∈ t.regs, HoonMap.get s.g.cond x = none := fun x hx =>
      hnc x (by rw [List.flatMap_cons]; exact List.mem_append_left _ hx)
    have hnc2 : ∀ x ∈ T.flatMap Wst.regs, HoonMap.get s.g.cond x = none := fun x hx =>
      hnc x (by rw [List.flatMap_cons]; exact List.mem_append_right _ hx)
    have hlabs' : (t.o :: T.map (·.o)).Nodup := hlabs
    obtain ⟨hl1, hl2⟩ := List.nodup_cons.1 hlabs'
    have key : ∀ (s1 : GenSf TM), SplW s1 s' T → StOK s1 → s1.g.cond = s.g.cond → s.g.bo ≤ s1.g.bo →
        s.g.re ≤ s1.g.re → s1.soft = s.soft →
        (∀ l, l < s.g.bo → l ≠ t.o → HoonMap.get s1.sofp l = HoonMap.get s.sofp l) →
        (∀ z ∈ t.nregs, s.g.re ≤ z ∨ z ∈ t.regs) →
        (∀ x, NoDef s x → (x ∈ t.regs → x ∈ t.nregs) → NoDef s1 x) →
        (∀ t' ∈ t :: T, ∀ z ∈ t'.nregs, s.g.re ≤ z ∨ z ∈ t'.regs) ∧
        ∀ x, (x ∈ (t :: T).flatMap Wst.regs → x ∈ (t :: T).flatMap Wst.nregs) → NoDef s x → NoDef s' x := by
      intro s1 rest hok1 hc1 hb1 hr1 hso1 hsp hreg1 hstep
      obtain ⟨rNT, ndT⟩ := SplW.nodef T rest hok1 nd2 (fun x hx => Nat.lt_of_lt_of_le (hlt2 x hx) hr1)
        (fun x hx => by rw [hc1]; exact hnc2 x hx)
        (fun t' ht' => Nat.lt_of_lt_of_le (hT t' (List.mem_cons_of_mem _ ht')) hb1) hl2
        (fun t' ht' hs => hpc t' (List.mem_cons_of_mem _ ht') (by
          rw [← hsp t'.o (hT t' (List.mem_cons_of_mem _ ht'))
            (fun e => hl1 (by rw [← e]; exact List.mem_map.2 ⟨t', ht', rfl⟩))]
          exact hs))
        (fun t' ht' o' c hc => hPl t' (List.mem_cons_of_mem _ ht') o' c (by rw [← hso1]; exact hc))
        (fun t' ht' => by rw [hso1]; exact hNb t' (List.mem_cons_of_mem _ ht'))
      refine ⟨fun t' ht' z hz => ?_, fun x hx hN => ?_⟩
      · rcases List.mem_cons.1 ht' with rfl | ht'
        · exact hreg1 z hz
        · exact (rNT t' ht' z hz).imp_left (fun h => Nat.le_trans hr1 h)
      · have hx' : x ∈ t.regs ++ T.flatMap Wst.regs → x ∈ t.nregs ++ T.flatMap Wst.nregs := hx
        refine ndT x (fun hxT => ?_) (hstep x hN (fun hxt => ?_))
        · rcases List.mem_append.1 (hx' (List.mem_append_right _ hxT)) with h | h
          · rcases hreg1 x h with h2 | h2
            · have := hlt2 x hxT; omega
            · exact (nd3 x h2 x hxT rfl).elim
          · exact h
        · rcases List.mem_append.1 (hx' (List.mem_append_left _ hxt)) with h | h
          · exact h
          · obtain ⟨t2, ht2, hx2⟩ := List.mem_flatMap.1 h
            rcases rNT t2 ht2 x hx2 with h2 | h2
            · have := hlt1 x hxt; omega
            · exact (nd3 x hxt x (List.mem_flatMap.2 ⟨t2, ht2, h2⟩) rfl).elim
    cases M with
    | @blk _ _ gb o sur sh st hs ts _ hn step hh ht rest =>
      obtain ⟨hok1, hcd, hbo, hre, hrg, hstp⟩ := split_step_nodef hok step nd1 hlt1 hnc1
        (hNb (⟨o, sur, hs, ts⟩ : Wst) (by simp)) (hPl (⟨o, sur, hs, ts⟩ : Wst) (by simp))
      have hsub : ∀ z ∈ (⟨o, sur, hs, ts⟩ : Wst).nregs, z ∈ flattenNeed sh.ned ++ flattenNeed st.ned := by
        intro z hz
        have hz' : z ∈ (hs ++ ts).flatMap (fun b => flattenNeed b.2.ned) := hz
        rw [List.flatMap_append] at hz'
        rcases List.mem_append.1 hz' with hz' | hz'
        · rcases hh with rfl | ⟨_, rfl⟩
          · exact List.mem_append_left _ (by simpa using hz')
          · simp at hz'
        · rcases ht with rfl | ⟨_, rfl⟩
          · exact List.mem_append_right _ (by simpa using hz')
          · simp at hz'
      exact key ⟨gb, s.soft, s.sofp⟩ rest hok1 hcd (Nat.le_of_eq hbo.symm) hre rfl (fun _ _ _ => rfl)
        (fun z hz => (hrg z (hsub z hz)).symm) (fun x hN hx => hstp x hN (fun h => hsub x (hx h)))
    | @lab _ s1 _ e bh bt _ hl step rest =>
      have hnl : noLax e.sure.ned = true :=
        hpc (⟨e.o, e.sure, entKeys bh, entKeys bt⟩ : Wst) (by simp) hl
      obtain ⟨p, hp, hok1, hso, hcd, hbo, hre, _, hsp, _, _, _, hrg, _, _, _⟩ :=
        softSplit_st step hok hnl nd1 hlt1 hnc1
      have enr : (⟨e.o, e.sure, entKeys bh, entKeys bt⟩ : Wst).nregs =
          (bh ++ bt).flatMap (fun b => flattenNeed b.sure.ned) := by
        simp [Wst.nregs, entKeys, List.flatMap_append, List.flatMap_map]
      exact key s1 rest hok1 hcd hbo hre hso hsp (fun z hz => by
          rw [enr] at hz
          obtain ⟨b, hb, hzb⟩ := List.mem_flatMap.1 hz
          exact ((hrg b hb z hzb).2).symm)
        (fun x hN hx => softSplit_nodef step hok hnl nd1 hlt1 hnc1 hN (fun h => by rw [← enr]; exact hx h))

set_option maxHeartbeats 1600000 in
/-- **(DEFS) and (ONCE) of `+split`**: the ops define registers of the need that is split, and none of the
registers of the halves. -/
theorem split_defs {s s' : GenSf TM} {nex : NextL LS} {hed tel : Lazy LS} {o : Nat}
    (h : splitLS nex s = some ((hed, tel, o), s')) (hok : StOK s) (G : GoalN s nex.laz nex.th)
    (hlax : laxOK nex.laz = true) (hkeys : KeysOK nex.laz) (hSP : SoftPiece s nex.laz) :
    Defs s s' (fun x => x ∈ lazyRegs nex.laz) ∧ ∀ x ∈ lazyRegs hed ++ lazyRegs tel, NoDef s' x := by
  obtain ⟨rfl, T, M, k1, k2, k3⟩ := splitLS_splW h hok
  clear h
  obtain ⟨bt, hbt, hpar⟩ := G.th_blk
  have ht : nex.th.there < s.g.bo := unpM_lt hok (by rw [hbt]; rfl)
  have hok1 : StOK (hopS s nex.th) :=
    StOK_emit hok _ (by simp [finTargets]; exact ht) (by simp [Opt.blockDefs])
      (by simp [Opt.finRegs, Opt.jmpRegs, G.th_args]) (by simp [finTargets]; exact G.th_soft)
  have hTk : ∀ t ∈ T, ∃ e ∈ nex.laz.ents, e.o = t.o ∧ e.sure = t.sur := fun t ht => by
    have hm : (t.o, t.sur) ∈ entKeys nex.laz.ents := by rw [← k1]; exact List.mem_map.2 ⟨t, ht, rfl⟩
    obtain ⟨e, he, hee⟩ := List.mem_map.1 hm
    exact ⟨e, he, congrArg Prod.fst hee, congrArg Prod.snd hee⟩
  have hTq : ∀ t ∈ T, (⟨t.o, t.sur, A 0, whole⟩ : Req) ∈ entries (A 0) nex.laz whole := fun t ht => by
    obtain ⟨e, he, h1, h2⟩ := hTk t ht
    rw [← h1, ← h2]; exact List.mem_map.2 ⟨e, he, rfl⟩
  have hTr : ((⟨s.g.bo, nex.laz.sure, [(s.g.bo, hed.sure)], [(s.g.bo, tel.sure)]⟩ : Wst) :: T).flatMap Wst.regs = lazyRegs nex.laz := by
    rw [lazyRegs_eq, entries_keys, ← k1, List.flatMap_cons]
    congr 1
    unfold regsOf
    rw [List.map_map, List.flatMap_map]
    rfl
  have hTlt : ∀ t ∈ T, t.o < s.g.bo := fun t ht => EntAt.lt hok (G.ent _ (hTq t ht))
  have hbo_no : HoonMap.get s.sofp s.g.bo = none := hok.sofp_none (Nat.le_refl _)
  have hlabsT : (((⟨s.g.bo, nex.laz.sure, [(s.g.bo, hed.sure)], [(s.g.bo, tel.sure)]⟩ : Wst) :: T).map (·.o)).Nodup := by
    have e1 : T.map (·.o) = (entries (A 0) nex.laz whole).map (·.o) := by
      rw [entries_keys, ← k1, List.map_map, List.map_map]; rfl
    show (s.g.bo :: T.map (·.o)).Nodup
    refine List.nodup_cons.2 ⟨fun hm => ?_, by rw [e1]; exact hkeys⟩
    obtain ⟨t, ht, e⟩ := List.mem_map.1 hm
    have := hTlt t ht
    have e' : t.o = s.g.bo := e
    omega
  have hEntH : ∀ (v : Noun) (f : Form), entries v hed f =
      T.flatMap (fun t => t.hs.map (fun b => (⟨b.1, b.2, v, f⟩ : Req))) := by
    intro v f; rw [entries_keys, k2, List.map_flatMap]
  have hEntT : ∀ (v : Noun) (f : Form), entries v tel f =
      T.flatMap (fun t => t.ts.map (fun b => (⟨b.1, b.2, v, f⟩ : Req))) := by
    intro v f; rw [entries_keys, k3, List.map_flatMap]
  have hperm : ∀ (x y : Noun) (fh ft : Form), (about x s.g.bo hed fh ++ about y s.g.bo tel ft).Perm
      (((⟨s.g.bo, nex.laz.sure, [(s.g.bo, hed.sure)], [(s.g.bo, tel.sure)]⟩ : Wst) :: T).flatMap (Wst.news x y fh ft)) := by
    intro x y fh ft
    rw [about_eq, about_eq, hEntH, hEntT, List.flatMap_cons]
    exact List.Perm.cons _ (List.perm_middle.trans (List.Perm.cons _ (perm_flatMap_append _ _ T)))
  have hNR : ∀ (x y : Noun) (fh ft : Form), regsOf (((⟨s.g.bo, nex.laz.sure, [(s.g.bo, hed.sure)], [(s.g.bo, tel.sure)]⟩ : Wst) :: T).flatMap (Wst.news x y fh ft)) =
      ((⟨s.g.bo, nex.laz.sure, [(s.g.bo, hed.sure)], [(s.g.bo, tel.sure)]⟩ : Wst) :: T).flatMap Wst.nregs := by
    intro x y fh ft
    rw [regsOf_flatMap]
    exact flatMap_congr_mem (fun t _ => regsOf_newsW x y fh ft t)
  have hPerm : (lazyRegs hed ++ lazyRegs tel).Perm (((⟨s.g.bo, nex.laz.sure, [(s.g.bo, hed.sure)], [(s.g.bo, tel.sure)]⟩ : Wst) :: T).flatMap Wst.nregs) := by
    rw [← hNR (A 0) (A 0) whole whole, ← regsOf_about (A 0) s.g.bo hed whole,
      ← regsOf_about (A 0) s.g.bo tel whole, ← regsOf_append]
    exact perm_regsOf (hperm (A 0) (A 0) whole whole)
  obtain ⟨rN, nD⟩ := SplW.nodef ((⟨s.g.bo, nex.laz.sure, [(s.g.bo, hed.sure)], [(s.g.bo, tel.sure)]⟩ : Wst) :: T) (s := hopS s nex.th) M hok1
    (by rw [hTr]; exact G.nodup)
    (fun x hx => G.regs x (by rw [← hTr]; exact hx))
    (fun x hx => G.ncond x (by rw [← hTr]; exact hx))
    (fun t ht => by
      rcases List.mem_cons.1 ht with rfl | ht
      · exact Nat.lt_succ_self _
      · exact Nat.lt_succ_of_lt (hTlt t ht))
    hlabsT
    (fun t ht hs => by
      rcases List.mem_cons.1 ht with rfl | ht
      · have hs' : (HoonMap.get s.sofp s.g.bo).isSome = true := hs
        rw [hbo_no] at hs'; cases hs'
      · obtain ⟨p, hp⟩ := isSome_get hs
        have hp' : HoonMap.get s.sofp t.o = some p := hp
        obtain ⟨c0, hc0⟩ := isSome_get (hok.sofp t.o p hp')
        exact (hSP _ (hTq t ht) p hp' c0 hc0).1)
    (fun t ht o' c hc => by
      rcases List.mem_cons.1 ht with rfl | ht
      · have h3 := hok.plain_lt (o := o') (c := c) hc
        have h4 := hok.last_lt (o := o') (c := c) hc
        show c.plain ≠ s.g.bo ∧ c.last ≠ s.g.bo
        omega
      · exact ⟨(G.own.ent _ (hTq t ht) o' c hc).2.1.symm, (G.own.ent _ (hTq t ht) o' c hc).1.symm⟩)
    (fun t ht => by
      rcases List.mem_cons.1 ht with rfl | ht
      · exact hok.soft_none (Nat.le_refl _)
      · exact EntAt.soft_none hok (G.ent _ (hTq t ht)))
  have hN0 : ∀ x, NoDef s x → NoDef (hopS s nex.th) x := fun x hN =>
    hN.emit ⟨[], [], Termin.hop nex.th⟩ (by simp [Opt.blockDefs])
  refine ⟨fun x hx hn hN => nD x (fun hm => absurd (by rw [← hTr]; exact hm) hn) (hN0 x hN), fun x hx => ?_⟩
  have hm := hPerm.mem_iff.1 hx
  refine nD x (fun _ => hm) (hN0 x ?_)
  obtain ⟨t, ht, hxt⟩ := List.mem_flatMap.1 hm
  rcases rN t ht x hxt with h2 | h2
  · exact NoDef.of_ge hok h2
  · exact G.once x (by rw [← hTr]; exact List.mem_flatMap.2 ⟨t, ht, h2⟩)

end Formalization.SkaModel.RunSpec
