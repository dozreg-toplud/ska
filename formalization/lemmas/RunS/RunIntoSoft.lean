import lemmas.RunS.RunSplitSoft
import lemmas.RunS.RunShapeInto
import lemmas.RunS.RunInto

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]
variable {blQ : Type} {blT : Formalization.SkaModel.Frame → blQ} {blO : Formalization.SkaModel.Frame → Formalization.SkaModel.Frame} {blG : Formalization.SkaModel.Trace → Prop} [Formalization.SkaModel.RunSpec.BlurAt blT blO blG]

/-! # (INTO) for a need with entries at soft labels: the walk

Track RN1, round of 2026-12-16 (Fable), SPEC-CASES section 7.16.  `+into` (Hoon line 6410) walks the entries of
the need.  An entry at a block is taken apart at its block (`into_step`); an entry at a soft label is taken apart
at the block of the bond of its call (`softInto_run`, the entry first among the requests).  The walk chains the
two kinds of steps; a request at a soft label is moved to the front of the list and back by `RunS_perm`
((NODES)).  Executed first: harness H19, rows `igWalk`, `igRev`.  The text of sections 3 to 5 is written from
`RunSplitSoft.lean` by `S/relink/ax/gen5.py` and then edited by hand.

1. `IntoN.nodup`, `SibL.regsEq`, `softInto_nodup`: the pieces of `+soft-into` name no register twice.
2. `softInto_st`: the state after `+soft-into` of one entry.
3. `IntW`: the steps of a walk.  `intW_law`: **the law of a walk**.
4. `intoLS_intW`: `+into` of the model is such a walk.
5. `into_runS`: **(INTO), the run line and the crash line, for a need with entries at soft labels**.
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

/-! ## 1. The pieces of `+soft-into` name no register twice -/

/-- The need of the new part and the needs of the siblings of the way name no register twice. -/
theorem IntoN.nodup : ∀ {N M axe : Nat} {ned nd : Need} {sibs : List (Bool × Need)} {K : List Pole},
    IntoN N M axe ned nd sibs K → (flattenNeed ned).Nodup →
    (flattenNeed nd ++ sibs.flatMap fun y => flattenNeed y.2).Nodup := by
  intro N M axe ned nd sibs K I
  induction I with
  | stop N axe ned h1 =>
    intro hnd
    simpa using hnd
  | step N N1 M axe h ned nh nt K0 nd sibs K h2 eh S hN hnd' hregs l1 l2 I ih =>
    intro _
    obtain ⟨n1, n2, n3⟩ := List.nodup_append.1 hnd'
    have hon : (flattenNeed (if h then nh else nt)).Nodup := by cases h <;> simp [n1, n2]
    have hoff : (flattenNeed (if h then nt else nh)).Nodup := by cases h <;> simp [n1, n2]
    have hreg1 : ∀ r ∈ flattenNeed (if h then nh else nt), r < N1 := by
      intro r hr
      cases h
      · exact (hregs r (List.mem_append_right _ hr)).1
      · exact (hregs r (List.mem_append_left _ hr)).1
    obtain ⟨_, _, f3, f4⟩ := I.facts hreg1 (by cases h <;> simp [l1, l2])
    have ih' := ih hon
    obtain ⟨a1, a2, a3⟩ := List.nodup_append.1 ih'
    -- a register of the sibling is below `N1` and no register of the half that the way goes into
    have hapart : ∀ z ∈ flattenNeed (if h then nt else nh), z < N1 ∧ z ∉ flattenNeed (if h then nh else nt) := by
      intro z hz
      cases h
      · exact ⟨(hregs z (List.mem_append_left _ hz)).1, fun hz' => n3 z hz z hz' rfl⟩
      · exact ⟨(hregs z (List.mem_append_right _ hz)).1, fun hz' => n3 z hz' z hz rfl⟩
    show (flattenNeed nd ++ (flattenNeed (if h then nt else nh) ++ sibs.flatMap fun y => flattenNeed y.2)).Nodup
    refine List.nodup_append.2 ⟨a1, List.nodup_append.2 ⟨hoff, a2, fun u hu v hv e => ?_⟩, fun u hu v hv e => ?_⟩
    · subst e
      obtain ⟨y, hy, hvy⟩ := List.mem_flatMap.1 hv
      obtain ⟨b1, b2⟩ := hapart u hu
      rcases ((f4 y hy).2 u hvy).2 with h3 | h3
      · exact b2 h3
      · omega
    · subst e
      rcases List.mem_append.1 hv with hv | hv
      · obtain ⟨b1, b2⟩ := hapart u hv
        rcases (f3.2 u hu).2 with h3 | h3
        · exact b2 h3
        · omega
      · exact a3 u hu u hv rfl

/-- The registers of the pieces of the siblings are the registers of the siblings, in the order of the way. -/
theorem SibL.regsEq {p : SoftPart} : ∀ {s : Nat} {sibs : List (Bool × Need)} {L : PieceL}, SibL p s sibs L →
    1 ≤ s → (L.flatMap fun x => flattenNeed x.2.1.ned) = sibs.flatMap fun y => flattenNeed y.2 := by
  intro s sibs L hL
  induction hL with
  | nil s => intro _; rfl
  | cons s h off rest L pl b hpl hrest ih =>
    intro hs
    rw [List.flatMap_cons, List.flatMap_cons, ih (by omega)]
    congr 1
    show flattenNeed (if off = Need.none then Need.none else fromPath off (2 * s + (if h then 1 else 0))) = flattenNeed off
    by_cases ho : off = Need.none
    · rw [if_pos ho, ho]
    · rw [if_neg ho, flatten_fromPath _ _ (by omega)]

/-- The registers of the entries of a run of `+soft-make`s are among those of the needs of its pieces, in
order. -/
theorem pieces_sub (way : LazyWay) : ∀ (L : PieceL),
    (∀ x ∈ L, x.2.2 = [] ∨ ∃ l, x.2.2 = [(⟨l, way, x.2.1⟩ : LazyEnt LS)]) →
    ((L.flatMap (·.2.2)).flatMap fun b => flattenNeed b.sure.ned).Sublist (L.flatMap fun x => flattenNeed x.2.1.ned)
  | [], _ => List.Sublist.refl _
  | x :: L, h => by
    have ih := pieces_sub way L (fun y hy => h y (List.mem_cons_of_mem _ hy))
    rw [List.flatMap_cons, List.flatMap_cons, List.flatMap_append]
    rcases h x (by simp) with e | ⟨l, e⟩
    · rw [e]
      exact ih.trans (List.sublist_append_right _ _)
    · rw [e]
      exact List.Sublist.append (by simp) ih

set_option maxHeartbeats 1600000 in
/-- **The pieces of `+soft-into`** (Hoon line 5372) **name no register twice.** -/
theorem softInto_nodup {e : LazyEnt LS} {axe : Nat} {s s' : GenSf TM} {bd out : List (LazyEnt LS)}
    (h : softInto e axe s = some ((bd, out), s')) (hok : StOK s) (hnl : noLax e.sure.ned = true)
    (hnd : (flattenNeed e.sure.ned).Nodup) (hreg : ∀ r ∈ flattenNeed e.sure.ned, r < s.g.re) :
    ((bd ++ out).flatMap fun b => flattenNeed b.sure.ned).Nodup := by
  obtain ⟨p, don, rec, g1, dd, dl, bd', bl, s3, sl, hg, hl, hs, e3, hdd, e4, hdl, hloop⟩ := softInto_eq h
  unfold intoSure at hs
  cases hk : intoLok axe e.sure.lok with
  | none => rw [hk] at hs; cases hs
  | some ll =>
    obtain ⟨ld, lr⟩ := ll
    rw [hk] at hs
    simp only [Option.bind_some] at hs
    cases hn : intoNeed axe e.sure.ned p.o s.g with
    | none => rw [hn] at hs; cases hs
    | some rr =>
      obtain ⟨⟨nd, nr⟩, g2⟩ := rr
      rw [hn] at hs
      simp only [Option.map_some] at hs
      cases hs
      obtain ⟨ha, sibs, K, I, enr, hprep⟩ := intoNeed_spec hn hok.nodrop hnl hnd hreg
      have hloop' : softIntoLoop p e.way bd' (rollSibs sibs) 1 axe bl sl = some ((bd, out), s') := by
        rw [← enr]; exact hloop
      obtain ⟨L, eres, mL, sL⟩ := softIntoLoop_spec p e.way bd' I 1 bl sl s' (bd, out) (Nat.le_refl 1) hloop'
      cases eres
      have hbo1 : g1.bo = s.g.bo := by rw [hprep.rest]
      have hlabB : ∀ l q, HoonMap.get (HoonMap.del s.sofp e.o) l = some q → l < g1.bo := by
        intro l q hq
        rw [HoonMap.get_del] at hq
        by_cases hl' : l = e.o
        · rw [if_pos hl'] at hq; cases hq
        · rw [if_neg hl'] at hq; rw [hbo1]; exact (hok.soft.lab l q hq).1
      have hmk : Mk p.o e.way ⟨g1, s.soft, HoonMap.del s.sofp e.o⟩
          ((dd, (⟨nd, ld⟩ : Sure LS), bd) ::
            (dl, (⟨Need.none, if axe = 1 then lr else HoonSet.put lr axe⟩ : Sure LS), bl) :: L) s' :=
        Mk.cons e3 (Mk.cons e4 mL)
      obtain ⟨_, _, _, _, _, m6, _⟩ := hmk.st hlabB
      have hsub := pieces_sub e.way _ (fun x hx => (m6 x hx).imp (fun a => a.1) (fun ⟨l, h1, _⟩ => ⟨l, h1⟩))
      have hperm : (bd ++ (L.reverse.flatMap (·.2.2) ++ bl)).Perm
          (((dd, (⟨nd, ld⟩ : Sure LS), bd) ::
            (dl, (⟨Need.none, if axe = 1 then lr else HoonSet.put lr axe⟩ : Sure LS), bl) :: L).flatMap (·.2.2)) := by
        rw [List.flatMap_cons, List.flatMap_cons]
        exact List.Perm.append_left bd (List.perm_append_comm.trans
          (List.Perm.append_left bl ((List.reverse_perm L).flatMap_right _)))
      refine (hperm.flatMap_right _).nodup_iff.2 (hsub.nodup ?_)
      rw [List.flatMap_cons, List.flatMap_cons, sL.regsEq (Nat.le_refl 1)]
      exact I.nodup hnd

/-! ## 1b. The needs that `+into-sure` hands back are tidy -/

theorem laxIn_consNeed {a b : Need} (ha : laxIn false a = true) (hb : laxIn false b = true) :
    laxIn false (consNeed a b) = true := by
  unfold consNeed; split
  · rfl
  · simp [laxIn, ha, hb]

/-- `+into-need` keeps "no pair in a `%lax` part" and "no pair of two `%none`s": the need of the new part is a
part of the need or a new register, and the need of the edited noun is `+cons-need` of the siblings of the way. -/
theorem IntoL.tidy : ∀ {N M axe : Nat} {ned nd : Need} {sibs : List (Bool × Need)} {C Mu : List Pole},
    IntoL N M axe ned nd sibs C Mu →
    (laxIn false ned = true → laxIn false nd = true ∧ laxIn false (rollSibs sibs) = true) ∧
    (NoPNN ned → NoPNN nd ∧ NoPNN (rollSibs sibs)) := by
  intro N M axe ned nd sibs C Mu I
  induction I with
  | stop N axe ned h1 => exact ⟨fun h => ⟨h, rfl⟩, fun h => ⟨h, trivial⟩⟩
  | step N N1 M axe hb ned nh nt c mm nd sibs C Mu h2 eh S hN hnd' hregs hK hc hm I ih =>
    refine ⟨fun hl => ?_, fun hn => ?_⟩
    · obtain ⟨a, b⟩ := S.laxH hl
      cases hb
      · obtain ⟨f1, f2⟩ := ih.1 b
        exact ⟨f1, laxIn_consNeed a f2⟩
      · obtain ⟨f1, f2⟩ := ih.1 a
        exact ⟨f1, laxIn_consNeed f2 b⟩
    · obtain ⟨a, b⟩ := S.noPNN hn
      cases hb
      · obtain ⟨f1, f2⟩ := ih.2 b
        exact ⟨f1, noPNN_consNeed a f2⟩
      · obtain ⟨f1, f2⟩ := ih.2 a
        exact ⟨f1, noPNN_consNeed f2 b⟩

/-- `+into-need` keeps the `%both` half of the normal form. -/
theorem IntoL.normB : ∀ {N M axe : Nat} {ned nd : Need} {sibs : List (Bool × Need)} {C Mu : List Pole},
    IntoL N M axe ned nd sibs C Mu → NoPNN ned → NoBNN ned → NoBNN nd ∧ NoBNN (rollSibs sibs) := by
  intro N M axe ned nd sibs C Mu I
  induction I with
  | stop N axe ned h1 => exact fun _ h => ⟨h, trivial⟩
  | step N N1 M axe hb ned nh nt c mm nd sibs C Mu h2 eh S hN hnd' hregs hK hc hm I ih =>
    intro hn hbn
    obtain ⟨a, b⟩ := S.noPNN hn
    obtain ⟨a', b'⟩ := S.noBNN hn hbn
    cases hb
    · obtain ⟨f1, f2⟩ := ih b b'
      exact ⟨f1, noBNN_consNeed a' f2⟩
    · obtain ⟨f1, f2⟩ := ih a a'
      exact ⟨f1, noBNN_consNeed f2 b'⟩

theorem intoSure_normB {axe : Nat} {sur sd sr : Sure LS} {o : Nat} {g g' : Gen TM}
    (hs : intoSure axe sur o g = some ((sd, sr), g')) (hd : g.drop = false)
    (hnd : (flattenNeed sur.ned).Nodup) (hlt : ∀ x ∈ flattenNeed sur.ned, x < g.re) :
    NoPNN sur.ned → NoBNN sur.ned → NoBNN sd.ned ∧ NoBNN sr.ned := by
  obtain ⟨lr, hl, hlr, hn⟩ := intoSure_some hs
  obtain ⟨_, sibs, C, Mu, I, enr, P0⟩ := intoNeed_specL hn hd hnd hlt
  rw [enr]
  exact I.normB

/-- **The two sure needs that `+into-sure` hands back are tidy** when the need is (Hoon lines 6345 and 6366). -/
theorem intoSure_tidy {axe : Nat} {sur sd sr : Sure LS} {o : Nat} {g g' : Gen TM}
    (hs : intoSure axe sur o g = some ((sd, sr), g')) (hd : g.drop = false)
    (hnd : (flattenNeed sur.ned).Nodup) (hlt : ∀ x ∈ flattenNeed sur.ned, x < g.re) :
    (laxIn false sur.ned = true → laxIn false sd.ned = true ∧ laxIn false sr.ned = true) ∧
    (NoPNN sur.ned → NoPNN sd.ned ∧ NoPNN sr.ned) := by
  obtain ⟨lr, hl, hlr, hn⟩ := intoSure_some hs
  obtain ⟨_, sibs, C, Mu, I, enr, P0⟩ := intoNeed_specL hn hd hnd hlt
  rw [enr]
  exact I.tidy

/-! ## 2. The state after `+soft-into` of one entry -/

set_option maxHeartbeats 800000 in
/-- **The state after `+soft-into`** (Hoon line 5372) of the entry `e` at a soft label of the call `p.o`: well
formed, the same soft calls and proxies, every old block with its parameters; the label of the entry is retired
and every other old label is as it was; the pieces are at new labels of the same call, each once; their
registers are those of the entry or new, each named once; the tags are as they were, and the open code of
every block but that of the bond of the call is as it was. -/
theorem softInto_st {e : LazyEnt LS} {axe : Nat} {s s' : GenSf TM} {bh bt : List (LazyEnt LS)}
    (h : softInto e axe s = some ((bh, bt), s')) (hok : StOK s) (hnl : noLax e.sure.ned = true)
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
  obtain ⟨p, g1, K, Lf, hg, ha, hprep, hmk, hPl, hperm, hK, hLf, hcut, hcrash, hNP, _, _, hIN, _⟩ :=
    softInto_gate h hok hnl hnd hreg
  obtain ⟨hok', hsoft, hgg, hle, hgone, hkeep, hnew, hents, hndl, hsure⟩ :=
    mk_ok hok hg hprep (fun q hq x hx => (hK q hq x hx).1) hIN.pure hmk hPl hperm
  have hcond : s'.g.cond = s.g.cond := by
    rw [hgg]; show g1.cond = _; rw [hprep.rest]
  have hre : s'.g.re = g1.re := by rw [hgg]
  have hunp1 : unpM s'.g = unpM g1 := by rw [hgg]; rfl
  have hu := unpM_prep hprep (fun z q hq y hy => by
      by_cases hz : z = p.o
      · rw [if_pos hz] at hq
        rcases (hK q hq y hy).2 with h2 | h2
        · exact hnc y h2
        · exact cond_none_of_ge hok h2
      · rw [if_neg hz] at hq; cases hq)
  refine ⟨p, hg, hok', hsoft, hcond, hle, by rw [hre]; exact hprep.re_le, ?_, hkeep,
    fun b hb => by obtain ⟨h1, h2, _, h4⟩ := hents b hb; exact ⟨h1, h2, h4⟩, hndl,
    softInto_nodup h hok hnl hnd hreg, ?_, by rw [hgg]; show g1.tags = _; rw [hprep.rest], ?_, ?_⟩
  · intro x b hb
    rw [hunp1, hu x, hb]
    exact ⟨_, rfl, rfl⟩
  · intro b hb r hr
    rw [hre]
    obtain ⟨y, hy, ey⟩ := hsure b hb
    rw [ey] at hr
    exact (hLf y hy).2 r hr
  · intro x hx
    rw [hunp1, hu x]
    cases HoonMap.get (unpM s.g) x with
    | none => rfl
    | some b => simp only [Option.map_some, if_neg hx, List.nil_append]
  · intro b hb
    obtain ⟨y, hy, ey⟩ := hsure b hb
    rw [ey]
    exact ⟨(hLf y hy).1, fun hn => hNP hn y hy⟩

/-! ## 3. The walk -/

/-- The request of the need that is taken apart, in the form that `+into-sure` leaves. -/
def Wst.oldI (axe : Nat) (x : Noun) (fd fr : Form) (t : Wst) : Req :=
  ⟨t.o, t.sur, x, intoForm fd fr axe t.sur.ned⟩

/-- The states of a walk of `+into` over entries: `+into-sure` at the block of an entry that is no soft label
(a need that asks nothing may be left out), `+soft-into` at an entry at a soft label.  In a step, `hs` are the
requests of the need of the new part and `ts` those of the need of the edited noun. -/
inductive IntW (axe : Nat) : GenSf TM → GenSf TM → List Wst → Prop
  | nil (s : GenSf TM) : IntW axe s s []
  | blk {s s' : GenSf TM} {gb : Gen TM} {o : Nat} {sur sh st : Sure LS} {hs ts : List (Nat × Sure LS)}
      {T : List Wst} (hn : HoonMap.get s.sofp o = none)
      (step : intoSure axe sur o s.g = some ((sh, st), gb))
      (hh : hs = [(o, sh)] ∨ (sureEmpty sh = true ∧ hs = []))
      (ht : ts = [(o, st)] ∨ (sureEmpty st = true ∧ ts = []))
      (rest : IntW axe ⟨gb, s.soft, s.sofp⟩ s' T) : IntW axe s s' (⟨o, sur, hs, ts⟩ :: T)
  | lab {s s1 s' : GenSf TM} {e : LazyEnt LS} {bh bt : List (LazyEnt LS)} {T : List Wst}
      (hl : (HoonMap.get s.sofp e.o).isSome = true)
      (step : softInto e axe s = some ((bh, bt), s1))
      (rest : IntW axe s1 s' T) : IntW axe s s' (⟨e.o, e.sure, entKeys bh, entKeys bt⟩ :: T)

/-- The first step of a walk at a block that is no soft label is `+into-sure`. -/
theorem IntW.head {axe : Nat} {s s' : GenSf TM} {t : Wst} {T : List Wst} (M : IntW axe s s' (t :: T))
    (hn : HoonMap.get s.sofp t.o = none) :
    ∃ sh st gb, intoSure axe t.sur t.o s.g = some ((sh, st), gb) ∧
      (t.hs = [(t.o, sh)] ∨ (sureEmpty sh = true ∧ t.hs = [])) ∧
      (t.ts = [(t.o, st)] ∨ (sureEmpty st = true ∧ t.ts = [])) := by
  generalize hL : t :: T = L at M
  cases M with
  | nil => cases hL
  | blk hn' step hh ht rest =>
    injection hL with h1 h2
    subst h1
    exact ⟨_, _, _, step, hh, ht⟩
  | @lab _ _ _ e bh bt _ hl step rest =>
    injection hL with h1 h2
    subst h1
    have hn' : HoonMap.get s.sofp e.o = none := hn
    rw [hn'] at hl; cases hl

/-! ## 3b. The law of a walk -/

set_option maxHeartbeats 6400000 in
/-- **The law of a walk of `+into`** over entries at blocks and at soft labels.  The state after is well formed,
with the same soft calls and proxies.  The halves name registers of the needs they split or new ones, none
twice.  An old label that is no entry is as it was; a half is at the block of its entry, or at a new label of the
call of its entry, each new label once.  Every old block stays with its parameters; the open code of a block
that is no block of an entry and no block of the bond of the call of an entry is as it was; the tags are as they
were.  The run of the state after under the requests of the halves about `d`
and `r` is the run of the state before under the requests of the needs about `x`, the noun `r` with `d` at `axe`.  The requests `L1` in
front are apart in registers pairwise and those at soft labels meet `SoftReqs`; no request of `L1`, `L2` and of
the frames names a register of the needs or is at the soft label of an entry. -/
theorem intW_law (axe : Nat) : ∀ (T : List Wst) {s s' : GenSf TM}, IntW axe s s' T → StOK s →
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
      edit? axe dn rn = some xn →
      HoonMap.get s.soft o = none → (∃ b, HoonMap.get (unpM s.g) o = some b ∧ b.par = []) →
      (∀ q ∈ L1 ++ L2 ++ w.frames, ∀ z ∈ flattenNeed q.sur.ned, z < s.g.re ∧ z ∉ T.flatMap Wst.regs) →
      (∀ q ∈ L1 ++ L2 ++ w.frames, q.o < s.g.bo ∧
        ∀ t ∈ T, (HoonMap.get s.sofp t.o).isSome = true → q.o ≠ t.o) →
      L1.Pairwise ApartR → SoftReqs s L1 →
      (∀ q ∈ labs s (L2 ++ w.frames), ∀ r ∈ flattenNeed q.sur.ned, r ∉ regsOf (labs s L1)) →
      RunS (gul := gul) w s' (jmp0 o) (L1 ++ (T.flatMap (Wst.news dn rn fd fr) ++ L2)) =
        RunS (gul := gul) w s (jmp0 o) (L1 ++ (T.map (Wst.oldI axe xn fd fr) ++ L2))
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
    obtain ⟨K, P, hok1, hndn, hregn, hunp1, hrun1⟩ := into_step (gul := gul) hok step (hlax (⟨o, sur, hs, ts⟩ : Wst) (by simp)) nd1 hlt1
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
    obtain ⟨hLS', hok', hso', hbo', hre', hcd', nN, rN, sO, hB, lN, hKp, hFr, hTg, kH, kT, aHT, hT1, hrun⟩ := intW_law axe T (s := ⟨gb, s.soft, s.sofp⟩) rest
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
        rw [if_neg (by rw [hn]; simp)]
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
      | some b => simp only [Option.map_some, at1, if_neg ho, List.nil_append]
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
      · have hl2 := (intoSure_tidy step hok.nodrop nd1 hlt1).1 (hlax (⟨o, sur, hs, ts⟩ : Wst) (by simp))
        have hn2 := (intoSure_tidy step hok.nodrop nd1 hlt1).2
        have hb2 := intoSure_normB step hok.nodrop nd1 hlt1
        have hbo : b.1 = o := hbs b hb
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
            · rw [List.mem_singleton.1 hb]; exact ⟨(hn2 hn).1, fun hB => (hb2 hn hB).1⟩
            · cases hb
          · rcases ht with rfl | ⟨_, rfl⟩
            · rw [List.mem_singleton.1 hb]; exact ⟨(hn2 hn).2, fun hB => (hb2 hn hB).2⟩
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
      have r1 := hrun1 w o0 xn dn rn fd fr L1 (T.map (Wst.oldI axe xn fd fr) ++ L2) hedit hsf ⟨b, hb1, hb2⟩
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
            ((L1 ++ Wst.news dn rn fd fr (⟨o, sur, hs, ts⟩ : Wst)) ++ (T.map (Wst.oldI axe xn fd fr) ++ L2)) =
          RunS (gul := gul) w (⟨gb, s.soft, s.sofp⟩ : GenSf TM) (jmp0 o0)
            (L1 ++ ([(⟨o, sh, dn, fd⟩ : Req), ⟨o, st, rn, fr⟩] ++ (T.map (Wst.oldI axe xn fd fr) ++ L2))) := by
        refine RunS_reqEq w _ ?_ ?_
        · rw [List.append_assoc]
          exact ReqEq.append (ReqEq.refl L1) (ReqEq.append hre (ReqEq.refl _))
        · show labs s _ = labs s _
          simp only [List.append_assoc, labs_append, hNl, hab]
      have e1 : L1 ++ (List.flatMap (Wst.news dn rn fd fr) ((⟨o, sur, hs, ts⟩ : Wst) :: T) ++ L2) =
          (L1 ++ Wst.news dn rn fd fr (⟨o, sur, hs, ts⟩ : Wst)) ++ (T.flatMap (Wst.news dn rn fd fr) ++ L2) := by simp
      have e3 : L1 ++ (List.map (Wst.oldI axe xn fd fr) ((⟨o, sur, hs, ts⟩ : Wst) :: T) ++ L2) =
          L1 ++ ⟨o, sur, xn, intoForm fd fr axe sur.ned⟩ :: (T.map (Wst.oldI axe xn fd fr) ++ L2) := by
        simp [Wst.oldI]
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
    obtain ⟨p1, hg1, hok1, hsoft, hcond, hle, hre1, hkeepB, hkeep, hents, hndl, hndr, hregs, htg1, hfr1, hpn1⟩ :=
      softInto_st step hok hnl nd1 hlt1 hnc1
    have hpp : p = p1 := by rw [hg] at hg1; exact Option.some.inj hg1
    subst hpp
    have hlabs' : (e.o :: T.map (·.o)).Nodup := hlabs
    have hkT : ∀ t' ∈ T, t'.o ≠ e.o := fun t' ht' e0 =>
      (List.nodup_cons.1 hlabs').1 (List.mem_map.2 ⟨t', ht', e0⟩)
    have hTo : ∀ t' ∈ T, t'.o < s.g.bo := fun t' ht' => (hT t' (List.mem_cons_of_mem _ ht')).1
    have hsp1 : ∀ t' ∈ T, HoonMap.get s1.sofp t'.o = HoonMap.get s.sofp t'.o :=
      fun t' ht' => hkeep t'.o (hTo t' ht') (hkT t' ht')
    obtain ⟨hLS', hok', hso', hbo', hre', hcd', nN, rN, sO, hB, lN, hKp, hFr, hTg, kH, kT, aHT, hT1, hrun⟩ := intW_law axe T (s := s1) rest hok1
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
    refine ⟨(softInto_labSub step hok hnl nd1 hlt1).trans hLS', hok', hso'.trans hsoft, by omega, by omega, hcd'.trans hcond, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hTg.trans htg1, ?_, ?_, ?_, ?_, ?_⟩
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
          by rw [← e2]; exact softInto_entTr step hok hnl nd1 hlt1 p hg b' hb' q hq⟩
        rw [← e1, sO b'.o h2 (fun t'' ht'' => by have := hTo t'' ht''; omega)]; exact hq
      · rcases hB t' ht' b hb with ⟨h1, h2, h3⟩ | ⟨p', q, h1, h2, h3, h4, h5⟩
        · exact Or.inl ⟨by rw [← hsp1 t' ht']; exact h1, h2, h3⟩
        · exact Or.inr ⟨p', q, by rw [← hsp1 t' ht']; exact h1, by omega, h3, h4, h5.1, h5.2.mono (by omega)⟩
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
      have hRo : ∀ q ∈ (T.map (Wst.oldI axe xn fd fr) ++ L2) ++ w.frames, q.o ≠ e.o ∧ q.o < s.g.bo := by
        intro q hq
        simp only [List.mem_append] at hq
        rcases hq with (hq | hq) | hq
        · obtain ⟨t', ht', rfl⟩ := List.mem_map.1 hq
          exact ⟨hkT t' ht', hTo t' ht'⟩
        · obtain ⟨h1, h2⟩ := hlab q (by simp [hq])
          exact ⟨h2 (⟨e.o, e.sure, entKeys bh, entKeys bt⟩ : Wst) (by simp) hl, h1⟩
        · obtain ⟨h1, h2⟩ := hlab q (by simp [hq])
          exact ⟨h2 (⟨e.o, e.sure, entKeys bh, entKeys bt⟩ : Wst) (by simp) hl, h1⟩
      have keyR : ∀ q ∈ (T.map (Wst.oldI axe xn fd fr) ++ L2) ++ w.frames, (HoonMap.get s.sofp q.o).isSome = true →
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
      have hSE : SoftReqs s (L1 ++ [Wst.oldI axe xn fd fr (⟨e.o, e.sure, entKeys bh, entKeys bt⟩ : Wst)]) := by
        refine hS.append (SoftReqs.one nd1 hlt1 (fun p' c' hp' hc' => (hpc (⟨e.o, e.sure, entKeys bh, entKeys bt⟩ : Wst) (by simp) p' c' hp' hc').2)) ?_ ?_
        · intro a ha b' hb' e0
          rw [List.mem_singleton.1 (mem_labs hb')] at e0
          exact (hL1o a (mem_labs ha)).2 e0
        · intro a ha b' hb' r hr hr'
          rw [List.mem_singleton.1 (mem_labs hb')] at hr'
          exact (hctx1 a (by simp [mem_labs ha]) r hr).2.1 hr'
      have hAE : (L1 ++ [Wst.oldI axe xn fd fr (⟨e.o, e.sure, entKeys bh, entKeys bt⟩ : Wst)]).Pairwise ApartR :=
        List.pairwise_append.2 ⟨hA, List.pairwise_singleton _ _, fun a ha b' hb' r hr hr' => by
          rw [List.mem_singleton.1 hb'] at hr'
          exact (hctx1 a (by simp [ha]) r hr).2.1 hr'⟩
      have p1 : RunS (gul := gul) w s (jmp0 o0) (([Wst.oldI axe xn fd fr (⟨e.o, e.sure, entKeys bh, entKeys bt⟩ : Wst)] ++ L1) ++ (T.map (Wst.oldI axe xn fd fr) ++ L2)) =
          RunS (gul := gul) w s (jmp0 o0) ((L1 ++ [Wst.oldI axe xn fd fr (⟨e.o, e.sure, entKeys bh, entKeys bt⟩ : Wst)]) ++ (T.map (Wst.oldI axe xn fd fr) ++ L2)) :=
        RunS_perm (gul := gul) w hok _ List.perm_append_comm hAE hSE (fun q hq r hr => by
          obtain ⟨k1, k2, k3⟩ := keyR q (mem_labs hq) (labs_some hq) r hr
          refine ⟨k1, fun h => ?_⟩
          rw [labs_append, regsOf_append] at h
          rcases List.mem_append.1 h with h | h
          · exact k3 h
          · obtain ⟨a, ha, hra⟩ := List.mem_flatMap.1 h
            rw [List.mem_singleton.1 (mem_labs ha)] at hra
            exact k2 hra) o0 ho0 hsf
      -- (2) the gate of `+soft-into`
      have g1 := softInto_run (gul := gul) w step hok hnl nd1 hlt1 hnc1 (L1 ++ (T.map (Wst.oldI axe xn fd fr) ++ L2))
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
        dn rn xn hedit (intoForm fd fr axe e.sure.ned) fd fr o0 ho0 hsf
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
      have hTN : ∀ q ∈ labs s1 ((T.map (Wst.oldI axe xn fd fr) ++ L2) ++ w.frames), ∀ r ∈ flattenNeed q.sur.ned,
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
      have p2 : RunS (gul := gul) w s1 (jmp0 o0) ((Wst.news dn rn fd fr (⟨e.o, e.sure, entKeys bh, entKeys bt⟩ : Wst) ++ L1) ++ (T.map (Wst.oldI axe xn fd fr) ++ L2)) =
          RunS (gul := gul) w s1 (jmp0 o0) ((L1 ++ Wst.news dn rn fd fr (⟨e.o, e.sure, entKeys bh, entKeys bt⟩ : Wst)) ++ (T.map (Wst.oldI axe xn fd fr) ++ L2)) :=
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
      have e2 : (Wst.news dn rn fd fr (⟨e.o, e.sure, entKeys bh, entKeys bt⟩ : Wst) ++ L1) ++ (T.map (Wst.oldI axe xn fd fr) ++ L2) = (bh.map (fun b => (⟨b.o, b.sure, dn, fd⟩ : Req)) ++
          bt.map (fun b => (⟨b.o, b.sure, rn, fr⟩ : Req))) ++ (L1 ++ (T.map (Wst.oldI axe xn fd fr) ++ L2)) := by
        rw [ePc, List.append_assoc]
      have e3 : L1 ++ (List.map (Wst.oldI axe xn fd fr) ((⟨e.o, e.sure, entKeys bh, entKeys bt⟩ : Wst) :: T) ++ L2) = (L1 ++ [Wst.oldI axe xn fd fr (⟨e.o, e.sure, entKeys bh, entKeys bt⟩ : Wst)]) ++ (T.map (Wst.oldI axe xn fd fr) ++ L2) := by
        simp
      rw [e1, r2, ← p2, e2, g1, e3, ← p1]
      rfl

/-! ## 4. The model's `+into` is such a walk -/

/-- The gate of `+into` at an entry at a soft label is `+soft-into`. -/
theorem intoEntS_soft {e : LazyEnt LS} {s s' : GenSf TM} {b c : List (LazyEnt LS)}
    (h : intoEntS axe e s = some ((b, c), s')) (hl : (HoonMap.get s.sofp e.o).isSome = true) :
    softInto e axe s = some ((b, c), s') := by
  unfold intoEntS at h
  obtain ⟨sof, s1, h1, h⟩ := bind_some h
  have h1' : some (HoonMap.get s.sofp e.o, s) = some (sof, s1) := h1
  obtain ⟨p, hp⟩ := isSome_get hl
  rw [hp] at h1'
  cases h1'
  exact h

/-- **The walk of `+into` over the entries of a need** is a walk `IntW`: at an entry that is no soft label in
the state it is reached in, `+into-sure` at its block, a half that asks nothing left out; at an entry at a soft
label, `+soft-into`.  The halves handed back are the halves of the steps, in the order of the entries. -/
theorem spinInto_intW (axe : Nat) : ∀ (es : List (LazyEnt LS)) {s s' : GenSf TM} {hs ts : List (List (LazyEnt LS))},
    spinSplit (intoEntS axe) es s = some ((hs, ts), s') →
    ∃ T, IntW axe s s' T ∧ T.map (fun t => (t.o, t.sur)) = entKeys es ∧
      entKeys hs.flatten = T.flatMap Wst.hs ∧ entKeys ts.flatten = T.flatMap Wst.ts
  | [], s, s', hs, ts, h => by
    have h' : some ((([] : List (List (LazyEnt LS))), ([] : List (List (LazyEnt LS)))), s) = some ((hs, ts), s') := h
    cases h'
    exact ⟨[], IntW.nil _, rfl, rfl, rfl⟩
  | e :: es, s, s', hs, ts, h => by
    have h0 : (intoEntS axe e >>= fun bc => spinSplit (intoEntS axe) es >>= fun r =>
        (pure (bc.1 :: r.1, bc.2 :: r.2) : CMS TM _)) s = some ((hs, ts), s') := h
    obtain ⟨⟨b, c⟩, s1, h1, h⟩ := bind_some h0
    obtain ⟨⟨bs, cs⟩, s2, h2, h⟩ := bind_some h
    have h' : some ((b :: bs, c :: cs), s2) = some ((hs, ts), s') := h
    cases h'
    obtain ⟨T, M, k1, k2, k3⟩ := spinInto_intW axe es h2
    cases hsf : HoonMap.get s.sofp e.o with
    | none =>
      obtain ⟨sh, st, g1, hsp, rfl, rfl, rfl⟩ := intoEntS_plain h1 hsf
      refine ⟨⟨e.o, e.sure, if sureEmpty sh then [] else [(e.o, sh)], if sureEmpty st then [] else [(e.o, st)]⟩ :: T,
        IntW.blk hsf hsp ?_ ?_ M, ?_, ?_, ?_⟩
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
      refine ⟨⟨e.o, e.sure, entKeys b, entKeys c⟩ :: T, IntW.lab hl (intoEntS_soft h1 hl) M, ?_, ?_, ?_⟩
      · show (e.o, e.sure) :: T.map (fun t => (t.o, t.sur)) = (e.o, e.sure) :: entKeys es
        rw [k1]
      · show entKeys (b ++ bs.flatten) = entKeys b ++ T.flatMap Wst.hs
        rw [← k2]; unfold entKeys; rw [List.map_append]
      · show entKeys (c ++ cs.flatten) = entKeys c ++ T.flatMap Wst.ts
        rw [← k3]; unfold entKeys; rw [List.map_append]

/-- **`+into`** (Hoon line 6410) of any need: a new block that hops to the `then` of the `next`, `+into-sure` of
the sure need at it, and a walk over the entries. -/
theorem intoLS_intW {axe : Nat} {s s' : GenSf TM} {nex : NextL LS} {hed tel : Lazy LS} {o : Nat}
    (h : intoLS nex axe s = some ((hed, tel, o), s')) (hok : StOK s) :
    o = s.g.bo ∧ ∃ T, IntW axe (hopS s nex.th) s'
        ((⟨s.g.bo, nex.laz.sure, [(s.g.bo, hed.sure)], [(s.g.bo, tel.sure)]⟩ : Wst) :: T) ∧
      T.map (fun t => (t.o, t.sur)) = entKeys nex.laz.ents ∧
      entKeys hed.ents = T.flatMap Wst.hs ∧ entKeys tel.ents = T.flatMap Wst.ts := by
  have hn : HoonMap.get (hopS s nex.th).sofp s.g.bo = none := hok.sofp_none (Nat.le_refl _)
  unfold intoLS at h
  obtain ⟨o1, s1, he, h⟩ := bind_some h
  rw [emit_eq s _ hok.nodrop] at he
  cases he
  obtain ⟨⟨hd, tl⟩, s2, hl, h⟩ := bind_some h
  have h' : some ((hd, tl, s.g.bo), s2) = some ((hed, tel, o), s') := h
  cases h'
  unfold intoLoopLS at hl
  obtain ⟨⟨sh, st⟩, s3, h1, hl⟩ := bind_some hl
  obtain ⟨g1, hg, rfl⟩ := liftS_some h1
  have hl : (if nex.laz.ents.isEmpty = true then
        (pure ((⟨sh, []⟩ : Lazy LS), (⟨st, []⟩ : Lazy LS)) : CMS TM (Lazy LS × Lazy LS))
      else (spinSplit (intoEntS axe) nex.laz.ents >>= fun r =>
        (pure ((⟨sh, r.1.flatten⟩ : Lazy LS), (⟨st, r.2.flatten⟩ : Lazy LS)) : CMS TM _)))
      (⟨g1, s.soft, s.sofp⟩ : GenSf TM) = some ((hed, tel), s') := hl
  by_cases hE : nex.laz.ents.isEmpty = true
  · rw [if_pos hE] at hl
    have hl' : some (((⟨sh, []⟩ : Lazy LS), (⟨st, []⟩ : Lazy LS)),
        (⟨g1, s.soft, s.sofp⟩ : GenSf TM)) = some ((hed, tel), s') := hl
    cases hl'
    have he0 : nex.laz.ents = [] := List.isEmpty_iff.1 hE
    exact ⟨rfl, [], IntW.blk hn hg (Or.inl rfl) (Or.inl rfl) (IntW.nil _), by rw [he0]; rfl, rfl, rfl⟩
  · rw [if_neg hE] at hl
    have hl2 : (spinSplit (intoEntS axe) nex.laz.ents >>= fun r =>
        (pure ((⟨sh, r.1.flatten⟩ : Lazy LS), (⟨st, r.2.flatten⟩ : Lazy LS)) : CMS TM _))
        (⟨g1, s.soft, s.sofp⟩ : GenSf TM) = some ((hed, tel), s') := hl
    obtain ⟨⟨hs, ts⟩, s4, h2, hl⟩ := bind_some hl2
    have hl' : some (((⟨sh, hs.flatten⟩ : Lazy LS), (⟨st, ts.flatten⟩ : Lazy LS)), s4) = some ((hed, tel), s') := hl
    cases hl'
    obtain ⟨T, M, k1, k2, k3⟩ := spinInto_intW axe nex.laz.ents h2
    exact ⟨rfl, T, IntW.blk hn hg (Or.inl rfl) (Or.inl rfl) M, k1, k2, k3⟩


/-! ## 5. (INTO) for a need with entries at soft labels -/

set_option maxHeartbeats 6400000 in
/-- **(INTO), the law of `+into`** (Hoon line 6410) **for any need of the class (PIECE)**: entries at blocks
and at soft labels.  The state after is well formed with the same soft calls; the registers of the two needs
handed back (`hed`, the need of the new part, and `tel`, the need of the edited noun) are new or those of the
need, none twice; an old label that is no entry of the need is as it was; an entry of the two needs is at the
block of an entry of the need that is no soft label, or at a new label of the call of an entry at a soft label.
Every old block stays with its parameters, the new block has none; the open code of an old block that is no
block of an entry, and no block of the bond of the call of an entry, is as it was; the tags are as they were; the
axis is not 0.  Both needs handed back are tidy as `+split`'s are (`laxOK`, `KeysOK`, and `NormA` when the need
is); an entry of them at a new label (a piece of an entry at a soft label) has no `%lax` part and names only
registers that are new or registers of its entry.  For the noun `xn` that is `rn` with `dn` at `axe`: the run of the new code from the new block
under the need of the new part about `dn` and the need of the edited noun about `rn` is the run of the old code
from the target of the `next` under the need about `xn`, when no entry of a rider and no request of a frame is
at a soft label of the need (`LabApart`).  Where `rn` has no part at `axe`, the run of the new code is a crash
on entry to the new block: the look at `axe` that `+into-sure` adds to the sure need (Hoon line 6356) fails;
this line asks nothing of the entries. -/
theorem into_runS {axe : Nat} {s s' : GenSf TM} {nex : NextL LS} {hed tel : Lazy LS} {o : Nat}
    (h : intoLS nex axe s = some ((hed, tel, o), s')) (hok : StOK s) (G : GoalN s nex.laz nex.th)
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
      HoonMap.get s'.sofp q.o = none) ∧ 1 ≤ axe ∧
    laxOK hed = true ∧ laxOK tel = true ∧
    (NormA nex.laz → (NormA hed ∧ NormA tel) ∧ (NormB nex.laz → NormB hed ∧ NormB tel)) ∧
    (∀ {σ : Type} (w : World σ) (xn dn rn : Noun) (fd fr : Form) (rs : List Rider),
      edit? axe dn rn = some xn →
      WOld w s (nex.laz :: rs.map (·.1)) → NeedsOK s (rs.map (·.1)) →
      RidersApart ((nex.laz, A 0, whole) :: rs) → LabApart s nex.laz (ridersE rs ++ w.frames) →
      ∃ f', RunS (gul := gul) w s' (jmp0 o) (riders o ((hed, dn, fd) :: (tel, rn, fr) :: rs)) =
        RunS (gul := gul) w s nex.th (riders nex.th.there ((nex.laz, xn, f') :: rs))) ∧
    ∀ {σ : Type} (w : World σ) (dn rn : Noun) (fd fr : Form) (rs : List Rider),
      edit? axe dn rn = Option.none →
      RunS (gul := gul) w s' (jmp0 o) (riders o ((hed, dn, fd) :: (tel, rn, fr) :: rs)) = some (Tone.two w.trace) := by
  obtain ⟨rfl, T, M, k1, k2, k3⟩ := intoLS_intW h hok
  clear h
  have hstep0 : ∃ gb, intoSure axe nex.laz.sure s.g.bo (hopS s nex.th).g = some ((hed.sure, tel.sure), gb) := by
    obtain ⟨sh, st, gb, hst, hh, ht'⟩ := M.head (hok.sofp_none (Nat.le_refl _))
    have e1 : hed.sure = sh := by
      rcases hh with e | ⟨_, e⟩
      · have e' : [(s.g.bo, hed.sure)] = [(s.g.bo, sh)] := e
        injection e' with e1 _
        exact (Prod.mk.inj e1).2
      · have e' : [(s.g.bo, hed.sure)] = ([] : List (Nat × Sure LS)) := e
        cases e'
    have e2 : tel.sure = st := by
      rcases ht' with e | ⟨_, e⟩
      · have e' : [(s.g.bo, tel.sure)] = [(s.g.bo, st)] := e
        injection e' with e1 _
        exact (Prod.mk.inj e1).2
      · have e' : [(s.g.bo, tel.sure)] = ([] : List (Nat × Sure LS)) := e
        cases e'
    exact ⟨gb, by rw [e1, e2]; exact hst⟩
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
  obtain ⟨hLS', hok', hso', hbo', hre', hcd', nN, rN, sO, hB, lN, hKp, hFr, hTg, kH, kT, aHT, hT1, hrun⟩ :=
    intW_law (gul := gul) axe ((⟨s.g.bo, nex.laz.sure, [(s.g.bo, hed.sure)], [(s.g.bo, tel.sure)]⟩ : Wst) :: T) (s := hopS s nex.th) M hok1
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
  have hperm : ∀ (dn rn : Noun) (fd fr : Form), (about dn s.g.bo hed fd ++ about rn s.g.bo tel fr).Perm
      (((⟨s.g.bo, nex.laz.sure, [(s.g.bo, hed.sure)], [(s.g.bo, tel.sure)]⟩ : Wst) :: T).flatMap (Wst.news dn rn fd fr)) := by
    intro dn rn fd fr
    rw [about_eq, about_eq, hEntH, hEntT, List.flatMap_cons]
    exact List.Perm.cons _ (List.perm_middle.trans (List.Perm.cons _ (perm_flatMap_append _ _ T)))
  have hNR : ∀ (dn rn : Noun) (fd fr : Form), regsOf (((⟨s.g.bo, nex.laz.sure, [(s.g.bo, hed.sure)], [(s.g.bo, tel.sure)]⟩ : Wst) :: T).flatMap (Wst.news dn rn fd fr)) =
      ((⟨s.g.bo, nex.laz.sure, [(s.g.bo, hed.sure)], [(s.g.bo, tel.sure)]⟩ : Wst) :: T).flatMap Wst.nregs := by
    intro dn rn fd fr
    rw [regsOf_flatMap]
    exact flatMap_congr_mem (fun t _ => regsOf_newsW dn rn fd fr t)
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
  have hoblk : ∃ b, HoonMap.get (unpM s'.g) s.g.bo = some b ∧ b.par = [] := by
    obtain ⟨b', hb', hp'⟩ := hKp s.g.bo _ (by rw [U1, if_pos rfl])
    exact ⟨b', hb', hp'⟩
  refine ⟨(LabSub.of_eq rfl).trans hLS', hok', hso1, rfl, hbo1, hre1, hcd1, hregs, hPerm.nodup_iff.2 nN, hP1, ?_, ?_, hoblk, ?_, hTg, hKh, hKt, hApart,
    (by obtain ⟨gb0, hstep⟩ := hstep0; exact intoSure_ax hstep), hLh, hLt, hNrm, ?_, ?_⟩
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
    exact hKp x b (by rw [U1, if_neg (Nat.ne_of_lt hx)]; exact hb)
  · intro x hx hne hnS
    rw [hFr x (fun t ht => by
      rcases List.mem_cons.1 ht with rfl | ht
      · refine ⟨fun e => by have e' : s.g.bo = x := e; omega, fun p hp => ?_⟩
        have hp' : HoonMap.get s.sofp s.g.bo = some p := hp
        rw [hbo_no] at hp'; cases hp'
      · exact ⟨hne _ (hTq t ht), fun p hp e => hnS ⟨_, hTq t ht, p, hp, Or.inl e⟩⟩), U1,
      if_neg (Nat.ne_of_lt hx)]
  · intro σ w xn dn rn fd fr rs hedit hW hN' hRA hLA
    refine ⟨intoFormL axe fd fr (((⟨s.g.bo, nex.laz.sure, [(s.g.bo, hed.sure)], [(s.g.bo, tel.sure)]⟩ : Wst) :: T).map Wst.spt), ?_⟩
    generalize hFd : intoFormL axe fd fr (((⟨s.g.bo, nex.laz.sure, [(s.g.bo, hed.sure)], [(s.g.bo, tel.sure)]⟩ : Wst) :: T).map Wst.spt) = F
    have hRA' : RidersApart ((nex.laz, xn, F) :: rs) :=
      (ridersApart_iff ((nex.laz, xn, F) :: rs)).2
        ((ridersApart_iff ((nex.laz, A 0, whole) :: rs)).1 hRA)
    have bF : ∀ q ∈ w.frames, q.o < s.g.bo := fun q hq => (hW.frames q hq).1
    have hE : ∀ q ∈ ridersE ((nex.laz, xn, F) :: rs), q.o < s.g.bo := by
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
    have r := hrun w s.g.bo xn dn rn fd fr [] (riders s.g.bo rs) hedit (hok.soft_none (Nat.le_refl _))
      ⟨_, by rw [U1, if_pos rfl], rfl⟩ hctx hlab5 List.Pairwise.nil (SoftReqs.nil _)
      (fun q _ r _ h => by simp [labs, regsOf] at h)
    rw [List.nil_append, List.nil_append] at r
    -- the side of the need
    have eR : RunS (gul := gul) w (hopS s nex.th) (jmp0 s.g.bo)
          (((⟨s.g.bo, nex.laz.sure, [(s.g.bo, hed.sure)], [(s.g.bo, tel.sure)]⟩ : Wst) :: T).map (Wst.oldI axe xn fd fr) ++ riders s.g.bo rs) =
        RunS (gul := gul) w (emitS s ⟨[], [], Termin.hop nex.th⟩) (jmp0 s.g.bo)
          (riders s.g.bo ((nex.laz, xn, F) :: rs)) := by
      have e0 : ((⟨s.g.bo, nex.laz.sure, [(s.g.bo, hed.sure)], [(s.g.bo, tel.sure)]⟩ : Wst) :: T).map (Wst.oldI axe xn fd fr) = (((⟨s.g.bo, nex.laz.sure, [(s.g.bo, hed.sure)], [(s.g.bo, tel.sure)]⟩ : Wst) :: T).map Wst.spt).map
          (fun t => (⟨t.o, t.sur, xn, intoForm fd fr axe t.sur.ned⟩ : Req)) := by
        rw [List.map_map]; rfl
      have e1 : about (xn) s.g.bo nex.laz F = (((⟨s.g.bo, nex.laz.sure, [(s.g.bo, hed.sure)], [(s.g.bo, tel.sure)]⟩ : Wst) :: T).map Wst.spt).map
          (fun t => (⟨t.o, t.sur, xn, F⟩ : Req)) := by
        rw [about_eq, entries_keys, ← k1]
        simp only [List.map_map]
        rfl
      have hndS : ((((⟨s.g.bo, nex.laz.sure, [(s.g.bo, hed.sure)], [(s.g.bo, tel.sure)]⟩ : Wst) :: T).map Wst.spt).flatMap Spt.regs).Nodup := by
        rw [List.flatMap_map]
        exact (by rw [hTr]; exact G.nodup : (((⟨s.g.bo, nex.laz.sure, [(s.g.bo, hed.sure)], [(s.g.bo, tel.sure)]⟩ : Wst) :: T).flatMap Wst.regs).Nodup)
      rw [riders_cons, e0, e1]
      refine RunS_reqEqU w _ (ReqEq.append ?_ (ReqEq.refl _)) ?_
      · subst hFd
        exact reqEq_forms _ _ _ _ (intoFormL_in axe fd fr _ hndS)
      · rw [labsU_append, labsU_append]
        congr 1
        rw [labsU_eq, labsU_eq]
        simp only [List.map_map]
        rfl
    -- the side of the halves
    have hlabB : ∀ t ∈ ((⟨s.g.bo, nex.laz.sure, [(s.g.bo, hed.sure)], [(s.g.bo, tel.sure)]⟩ : Wst) :: T), labs s' (Wst.news dn rn fd fr t) =
        if (HoonMap.get s.sofp t.o).isSome = true then Wst.news dn rn fd fr t else [] := by
      intro t ht
      by_cases hs : (HoonMap.get s.sofp t.o).isSome = true
      · rw [if_pos hs]
        unfold labs
        refine List.filter_eq_self.2 (fun q hq => ?_)
        obtain ⟨b, hb, e1, _⟩ := mem_newsW hq
        rcases hB t ht b hb with ⟨h1, _, _⟩ | ⟨_, p', _, _, _, h4, _⟩
        · have h1' : HoonMap.get s.sofp t.o = none := h1
          rw [h1'] at hs; cases hs
        · rw [e1, h4]; rfl
      · rw [if_neg hs]
        refine labs_nil_of (fun q hq => ?_)
        obtain ⟨b, hb, e1, _⟩ := mem_newsW hq
        rcases hB t ht b hb with ⟨_, _, h3⟩ | ⟨p, _, h1, _⟩
        · rw [e1]; exact h3
        · exfalso; apply hs
          have h1' : HoonMap.get s.sofp t.o = some p := h1
          rw [h1']; rfl
    have hlabsB : (labs s' (((⟨s.g.bo, nex.laz.sure, [(s.g.bo, hed.sure)], [(s.g.bo, tel.sure)]⟩ : Wst) :: T).flatMap (Wst.news dn rn fd fr))).map (·.o) =
        ((⟨s.g.bo, nex.laz.sure, [(s.g.bo, hed.sure)], [(s.g.bo, tel.sure)]⟩ : Wst) :: T).flatMap (Wst.labs (hopS s nex.th)) := by
      rw [labs_flatMap, List.map_flatMap]
      refine flatMap_congr_mem (fun t ht => ?_)
      rw [hlabB t ht]
      show _ = if (HoonMap.get s.sofp t.o).isSome = true then (t.hs ++ t.ts).map (·.1) else []
      by_cases hs : (HoonMap.get s.sofp t.o).isSome = true
      · rw [if_pos hs, if_pos hs]
        unfold Wst.news
        rw [List.map_append, List.map_append, List.map_map, List.map_map]
        rfl
      · rw [if_neg hs, if_neg hs]; rfl
    have hSB : SoftReqs s' (((⟨s.g.bo, nex.laz.sure, [(s.g.bo, hed.sure)], [(s.g.bo, tel.sure)]⟩ : Wst) :: T).flatMap (Wst.news dn rn fd fr)) := by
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
        r < s'.g.re ∧ r ∉ regsOf (labs s' (((⟨s.g.bo, nex.laz.sure, [(s.g.bo, hed.sure)], [(s.g.bo, tel.sure)]⟩ : Wst) :: T).flatMap (Wst.news dn rn fd fr))) := by
      intro q hq r hr
      obtain ⟨h1, h2⟩ := hctx q (by rw [List.nil_append]; exact mem_labs hq) r hr
      refine ⟨by omega, fun h => ?_⟩
      obtain ⟨a, ha, hra⟩ := List.mem_flatMap.1 h
      obtain ⟨t, ht, hat⟩ := List.mem_flatMap.1 (mem_labs ha)
      rcases (rN t ht r (regs_newsW hat r hra)).2 with h3 | h3
      · have h3' : s.g.re ≤ r := h3
        omega
      · exact h2 (List.mem_flatMap.2 ⟨t, ht, h3⟩)
    have eL : RunS (gul := gul) w s' (jmp0 s.g.bo) (riders s.g.bo ((hed, dn, fd) :: (tel, rn, fr) :: rs)) =
        RunS (gul := gul) w s' (jmp0 s.g.bo) (((⟨s.g.bo, nex.laz.sure, [(s.g.bo, hed.sure)], [(s.g.bo, tel.sure)]⟩ : Wst) :: T).flatMap (Wst.news dn rn fd fr) ++ riders s.g.bo rs) := by
      rw [riders_cons, riders_cons, ← List.append_assoc]
      exact RunS_perm (gul := gul) w hok' _ (hperm dn rn fd fr) (pairwise_of_nodup (by rw [hNR]; exact nN)) hSB hTB
        s.g.bo hbo1 (by rw [hso1]; exact hok.soft_none (Nat.le_refl _))
    rw [eL, r]
    exact eR
  · -- the edited noun has no part at the axis: the look at the axis fails at the new block
    intro σ w dn rn fd fr rs hno
    obtain ⟨gb0, hstep⟩ := hstep0
    obtain ⟨lr, _, hlr, _⟩ := intoSure_some hstep
    have hne1 : axe ≠ 1 := fun e => by rw [e, edit?_one] at hno; cases hno
    have hsl : (slot? axe rn).isSome = false := by
      cases hsl' : (slot? axe rn).isSome with
      | false => rfl
      | true =>
        have := IntoLook.edit_isSome (x := dn) hsl'
        rw [hno] at this; cases this
    have hq : ∀ m, fillReq m ⟨s.g.bo, tel.sure, rn, fr⟩ = Option.none := by
      intro m
      unfold fillReq
      rw [if_neg]
      intro hall
      have hall' := List.all_eq_true.1 hall axe (by
        show axe ∈ HoonSet.toList tel.sure.lok
        rw [hlr, if_neg hne1]; exact (HoonSet.mem_put lr axe axe).2 (Or.inl rfl))
      rw [hsl] at hall'; cases hall'
    obtain ⟨b0, hb0, hp0⟩ := hoblk
    refine RunS_entry_crash w s.g.bo b0 _ hb0 hp0 (by rw [hso1]; exact hok.soft_none (Nat.le_refl _)) ?_
    refine fills_none_has _ _ ⟨s.g.bo, tel.sure, rn, fr⟩ (List.mem_filter.2 ⟨List.mem_append_left _ ?_, by simp⟩) hq
    rw [riders_cons, riders_cons, about_eq, about_eq]
    simp

/-! ## (JUMPS) of `+into` (since 2026-12-17, Fable) -/

/-- A walk of `+into` keeps the terminators. -/
theorem IntW.finKeep {axe : Nat} {s s' : GenSf TM} {T : List Wst} (M : IntW axe s s' T) :
    FinKeep s.g.blocks s'.g.blocks := by
  induction M with
  | nil s => exact FinKeep.refl _
  | blk hn step hh ht rest ih => exact (FK.intoSure _ _ _ _ _ _ step).trans ih
  | lab hl step rest ih => exact (softInto_fk step).trans ih

/-- **(JUMPS) of `+into`**: the new block hops to the target of the need, and every other block keeps its
terminator; the soft calls are as they were (`hso`, from `into_runS`). -/
theorem into_jmps {axe : Nat} {s s' : GenSf TM} {nex : NextL LS} {hed tel : Lazy LS} {o : Nat}
    (h : intoLS nex axe s = some ((hed, tel, o), s')) (hok : StOK s) (hso : s'.soft = s.soft) :
    Jmps s s' (fun t => t = nex.th.there) := by
  obtain ⟨_, T, M, _⟩ := intoLS_intW h hok
  intro t ht hn hj
  have j1 : NoJmp (hopS s nex.th) t := hj.emit ⟨[], [], Termin.hop nex.th⟩ (by simp [finTargets]; exact hn)
  exact j1.finKeep M.finKeep hso

/-- **(EPI-DOM) of `+into`** (the twin of `into_jmps`); `keep` and `hnew` are conjuncts of `into_runS`. -/
theorem into_ej {axe : Nat} {s s' : GenSf TM} {nex : NextL LS} {hed tel : Lazy LS} {o : Nat}
    (h : intoLS nex axe s = some ((hed, tel, o), s')) (hok : StOK s) (hso : s'.soft = s.soft)
    (hth : nex.th.there < s.g.bo)
    (keep : ∀ x b, HoonMap.get (unpM s.g) x = some b →
      ∃ b', HoonMap.get (unpM s'.g) x = some b' ∧ b'.par = b.par)
    (hnew : ∃ b, HoonMap.get (unpM s'.g) s.g.bo = some b ∧ b.par = []) :
    EJ s.g.bo s s' (fun t => t = nex.th.there) := by
  obtain ⟨_, T, M, _⟩ := intoLS_intW h hok
  exact EJ.hopFin hok nex.th hth M.finKeep.fin hso keep hnew

/-- (TH-NOJMP) of `+into`, since 2026-12-20: a label that is not the target of the need is a jump target only
if it was one. -/
theorem into_noJmp {axe : Nat} {s s' : GenSf TM} {nex : NextL LS} {hed tel : Lazy LS} {o : Nat}
    (h : intoLS nex axe s = some ((hed, tel, o), s')) (hok : StOK s) (hso : s'.soft = s.soft) {t : Nat}
    (hj : NoJmp s t) (ht : t ≠ nex.th.there) : NoJmp s' t := by
  obtain ⟨_, T, M, _⟩ := intoLS_intW h hok
  have j1 : NoJmp (hopS s nex.th) t := hj.emit ⟨[], [], Termin.hop nex.th⟩ (fun hm => ht (List.mem_singleton.1 hm))
  exact j1.finKeep M.finKeep hso

/-- **A walk of `+into` puts ops in front without a `%hed` / `%tal`** (track W, 2026-12-23), which write registers
of the needs or new ones: for the field `cel` of `BlkShape`. -/
theorem IntW.frontD {D : Nat → Prop} {axe : Nat} {s s' : GenSf TM} {T : List Wst} (M : IntW axe s s' T) :
    (∀ x ∈ T.flatMap Wst.regs, D x) → (∀ x, s.g.re ≤ x → D x) → FrontD D s.g s'.g := by
  induction M with
  | nil s => exact fun _ _ => FrontD.refl D _
  | blk hn step hh ht rest ih =>
    intro hT hD
    have f1 := frontD_intoSure (D := D) step
      (fun x hx => hT x (by rw [List.flatMap_cons]; exact List.mem_append_left _ hx)) hD
    exact f1.trans (ih (fun x hx => hT x (by rw [List.flatMap_cons]; exact List.mem_append_right _ hx))
      (fun x hx => hD x (Nat.le_trans f1.2.1 hx)))
  | lab hl step rest ih =>
    intro hT hD
    have f1 := softInto_frontD (D := D) step
      (fun x hx => hT x (by rw [List.flatMap_cons]; exact List.mem_append_left _ hx)) hD
    exact f1.trans (ih (fun x hx => hT x (by rw [List.flatMap_cons]; exact List.mem_append_right _ hx))
      (fun x hx => hD x (Nat.le_trans f1.2.1 hx)))

/-- **(BLK-SHAPE) of `+into`** (Fable 5.2, run 43): the new block hops without arguments to the target of the
need, which is no block with parameters, and every other block keeps its parameters and its terminator. -/
theorem into_shape {axe : Nat} {s s' : GenSf TM} {nex : NextL LS} {hed tel : Lazy LS} {o : Nat}
    (h : intoLS nex axe s = some ((hed, tel, o), s')) (hok : StOK s) (hth : nex.th.there < s.g.bo)
    (ha : nex.th.args = []) (hb : NoPar s nex.th.there) (hS : BlkShape s)
    (hnc : ∀ x ∈ lazyRegs nex.laz, HoonMap.get s.g.cond x = none)
    (hso : s'.soft = s.soft) (hG : CelG s nex.laz nex.th)
    (hfr : ∀ x, x < s.g.bo → (∀ q ∈ entries (A 0) nex.laz whole, q.o ≠ x) → ¬ SoftBlk s nex.laz x →
      HoonMap.get (unpM s'.g) x = HoonMap.get (unpM s.g) x) (hO : RawOnceB s') : BlkShape s' := by
  obtain ⟨_, T, M, k1, _, _⟩ := intoLS_intW h hok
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

/-- **(K) of `+into`** (run 46), and the block that it hands back is guarded. -/
theorem into_celKeep {axe : Nat} {s s' : GenSf TM} {nex : NextL LS} {hed tel : Lazy LS} {o : Nat}
    (h : intoLS nex axe s = some ((hed, tel, o), s')) (hok : StOK s) : CelKeep s s' ∧ CelLab s' s.g.bo := by
  obtain ⟨_, T, M, _⟩ := intoLS_intW h hok
  exact frontHop_celKeep (M.frontD (D := fun _ => True) (fun _ _ => trivial) (fun _ _ => trivial))

/-- **(PAR-KEEP) of `+into`** (run 47). -/
theorem into_parKeep {axe : Nat} {s s' : GenSf TM} {nex : NextL LS} {hed tel : Lazy LS} {o : Nat}
    (h : intoLS nex axe s = some ((hed, tel, o), s')) (hok : StOK s) : ParKeep s s' := by
  obtain ⟨_, T, M, _⟩ := intoLS_intW h hok
  exact frontHop_parKeep (M.frontD (D := fun _ => True) (fun _ _ => trivial) (fun _ _ => trivial))

/-- **(FRONT) of `+into`** (Fable 5.2, run 44): in the open code every old block keeps its parameters and its
terminator and gets ops only in front (`FinKeep`). -/
theorem into_front {axe : Nat} {s s' : GenSf TM} {nex : NextL LS} {hed tel : Lazy LS} {o : Nat}
    (h : intoLS nex axe s = some ((hed, tel, o), s')) (hok : StOK s) (hcd : s'.g.cond = s.g.cond) :
    ∀ x b, HoonMap.get (unpM s.g) x = some b →
      ∃ K, HoonMap.get (unpM s'.g) x = some ⟨b.par, K ++ b.body, b.fin⟩ := by
  intro x b hb
  obtain ⟨_, T, M, _⟩ := intoLS_intW h hok
  have hx : x < s.g.bo := unpM_lt hok (by rw [hb]; rfl)
  have U := get_unpM_emitS s (⟨[], [], Termin.hop nex.th⟩ : Blob) x
  rw [if_neg (Nat.ne_of_lt hx)] at U
  exact M.finKeep.front (s := hopS s nex.th) hcd x b (U.trans hb)

/-! ## 7. (DEFS) and (ONCE) of `+into` (since 2026-12-17, Fable) -/

/-- **The ops of `+into-need` on a need with no `%lax` define registers of the need or new ones, and none of
the need of the new part or of a sibling of the way.** -/
theorem IntoN.dfs : ∀ {N M axe : Nat} {ned nd : Need} {sibs : List (Bool × Need)} {K : List Pole},
    IntoN N M axe ned nd sibs K → (flattenNeed ned).Nodup → (∀ z ∈ flattenNeed ned, z < N) →
    noLax ned = true → ∀ p ∈ K, ∀ d, Opt.aliasDst p = some d →
      (d ∈ flattenNeed ned ∨ N ≤ d) ∧ d < M ∧ d ∉ flattenNeed nd ∧ ∀ y ∈ sibs, d ∉ flattenNeed y.2 := by
  intro N M axe ned nd sibs K I
  induction I with
  | stop N axe ned h1 =>
    intro hnd hreg hnl p hp
    cases hp
  | step N N1 M axe h ned nh nt K0 nd sibs K h2 eh S hN hnd' hregs l1 l2 I ih =>
    intro hnd hreg hnl p hp d hd
    obtain ⟨n1, n2, n3⟩ := List.nodup_append.1 hnd'
    have hon : (flattenNeed (if h then nh else nt)).Nodup := by cases h <;> simp [n1, n2]
    have hl1 : noLax (if h then nh else nt) = true := by cases h <;> simp [l1, l2]
    have hon3 : ∀ z ∈ flattenNeed (if h then nh else nt),
        z < N1 ∧ (z ∈ flattenNeed ned ∨ N ≤ z) ∧ z ∈ flattenNeed nh ++ flattenNeed nt := by
      intro z hz
      cases h
      · exact ⟨(hregs z (List.mem_append_right _ hz)).1, (hregs z (List.mem_append_right _ hz)).2,
          List.mem_append_right _ hz⟩
      · exact ⟨(hregs z (List.mem_append_left _ hz)).1, (hregs z (List.mem_append_left _ hz)).2,
          List.mem_append_left _ hz⟩
    have hapart : ∀ z ∈ flattenNeed (if h then nt else nh),
        z < N1 ∧ z ∉ flattenNeed (if h then nh else nt) ∧ z ∈ flattenNeed nh ++ flattenNeed nt := by
      intro z hz
      cases h
      · exact ⟨(hregs z (List.mem_append_left _ hz)).1, fun hz' => n3 z hz z hz' rfl, List.mem_append_left _ hz⟩
      · exact ⟨(hregs z (List.mem_append_right _ hz)).1, fun hz' => n3 z hz' z hz rfl, List.mem_append_right _ hz⟩
    have hreg1 : ∀ r ∈ flattenNeed (if h then nh else nt), r < N1 := fun r hr => (hon3 r hr).1
    obtain ⟨f1, _, f3, f4⟩ := I.facts hreg1 hl1
    rcases List.mem_append.1 hp with hp | hp
    · obtain ⟨g1, g2, g3, g4⟩ := ih hon hreg1 hl1 p hp d hd
      refine ⟨g1.elim (fun h1 => (hon3 d h1).2.1) (fun h1 => Or.inr (Nat.le_trans hN h1)), g2, g3,
        fun y hy hm => ?_⟩
      rcases List.mem_cons.1 hy with rfl | hy
      · obtain ⟨h4, h5, _⟩ := hapart d hm
        rcases g1 with g1 | g1
        · exact h5 g1
        · omega
      · exact g4 y hy hm
    · obtain ⟨g1, g2⟩ := S.dfs hnd hreg p hp d hd
      have hdN := hreg d g1
      refine ⟨Or.inl g1, by omega, fun hm => ?_, fun y hy hm => ?_⟩
      · rcases (f3.2 d hm).2 with h3 | h3
        · exact g2 (hon3 d h3).2.2
        · omega
      · rcases List.mem_cons.1 hy with rfl | hy
        · exact g2 (hapart d hm).2.2
        · rcases ((f4 y hy).2 d hm).2 with h3 | h3
          · exact g2 (hon3 d h3).2.2
          · omega

set_option maxHeartbeats 800000 in
/-- **(DEFS) of `+soft-into`**: a register that nothing writes is written by nothing after, when it is a
register of a piece, or an old register that the need of the entry does not name, or a register that the step
did not make. -/
theorem softInto_nodef {e : LazyEnt LS} {axe : Nat} {s s' : GenSf TM} {bh bt : List (LazyEnt LS)}
    (h : softInto e axe s = some ((bh, bt), s')) (hok : StOK s) (hnl : noLax e.sure.ned = true)
    (hnd : (flattenNeed e.sure.ned).Nodup) (hreg : ∀ r ∈ flattenNeed e.sure.ned, r < s.g.re)
    (hnc : ∀ r ∈ flattenNeed e.sure.ned, HoonMap.get s.g.cond r = none) {x : Nat} (hN : NoDef s x)
    (hx : x ∈ (bh ++ bt).flatMap (fun b => flattenNeed b.sure.ned) ∨
      (x < s.g.re ∧ x ∉ flattenNeed e.sure.ned) ∨ s'.g.re ≤ x) :
    NoDef s' x := by
  haveI : Formalization.SkaModel.Comp.LibAt Formalization.SkaModel.Comp.libRow := ⟨⟩
  obtain ⟨p, g1, K, Lf, hg, ha, hprep, hmk, hPl, hperm, hK, hLf, hcut, hcrash, hNP, nd, sibs, I, hLn⟩ :=
    softInto_gate h hok hnl hnd hreg
  obtain ⟨hok', hsoft, hgg, hle, hgone, hkeep, hnew, hents, hndl, hsure⟩ :=
    mk_ok hok hg hprep (fun q hq x hx => (hK q hq x hx).1) I.pure hmk hPl hperm
  have hre : s'.g.re = g1.re := by rw [hgg]
  have hunp1 : unpM s'.g = unpM g1 := by rw [hgg]; rfl
  have hu := unpM_prep hprep (fun z q hq y hy => by
      by_cases hz : z = p.o
      · rw [if_pos hz] at hq
        rcases (hK q hq y hy).2 with h2 | h2
        · exact hnc y h2
        · exact cond_none_of_ge hok h2
      · rw [if_neg hz] at hq; cases hq)
  refine hN.prepU hsoft (fun z => if z = p.o then K else []) (fun o' => by rw [hunp1]; exact hu o')
    (fun o' q hq d hd e' => ?_)
  have hqK : q ∈ K := by
    by_cases hz : o' = p.o
    · rw [if_pos hz] at hq; exact hq
    · rw [if_neg hz] at hq; cases hq
  obtain ⟨h1, h2, h3, h4⟩ := I.dfs hnd hreg hnl q hqK d hd
  rw [e'] at h1 h2 h3 h4
  rcases hx with hx | hx | hx
  · obtain ⟨b, hb, hxb⟩ := List.mem_flatMap.1 hx
    obtain ⟨y, hy, ey⟩ := hsure b hb
    rw [ey] at hxb
    rcases hLn y hy with e1 | e1 | ⟨y', hy', e1⟩
    · rw [e1] at hxb; exact h3 hxb
    · rw [e1] at hxb; cases hxb
    · rw [e1] at hxb; exact h4 y' hy' hxb
  · rcases h1 with h1 | h1
    · exact hx.2 h1
    · omega
  · rw [hre] at hx; omega

set_option maxHeartbeats 1600000 in
/-- **(DEFS) of a walk of `+into`**: the walk makes registers and no register is lost; a register of a need
handed back is below `re-gen` after, and is new or a register of the need it comes from; and a register that
nothing writes is written by nothing after the walk, when it is a register of a need handed back, or an old
register that no need of the walk names, or a register that the walk did not make. -/
theorem IntW.nodef {axe : Nat} : ∀ (T : List Wst) {s s' : GenSf TM}, IntW axe s s' T → StOK s →
    (T.flatMap Wst.regs).Nodup → (∀ x ∈ T.flatMap Wst.regs, x < s.g.re) →
    (∀ x ∈ T.flatMap Wst.regs, HoonMap.get s.g.cond x = none) →
    (∀ t ∈ T, t.o < s.g.bo) → (T.map (·.o)).Nodup →
    (∀ t ∈ T, (HoonMap.get s.sofp t.o).isSome = true → noLax t.sur.ned = true) →
    (∀ t ∈ T, ∀ o' c, HoonMap.get s.soft o' = some c → c.plain ≠ t.o ∧ c.last ≠ t.o) →
    (∀ t ∈ T, HoonMap.get s.soft t.o = none) →
    s.g.re ≤ s'.g.re ∧ (∀ t ∈ T, ∀ z ∈ t.nregs, z < s'.g.re ∧ (s.g.re ≤ z ∨ z ∈ t.regs)) ∧
    ∀ x, (x ∈ T.flatMap Wst.nregs ∨ (x < s.g.re ∧ x ∉ T.flatMap Wst.regs) ∨ s'.g.re ≤ x) →
      NoDef s x → NoDef s' x
  | [], s, s', M, hok, _, _, _, _, _, _, _, _ => by
    cases M
    exact ⟨Nat.le_refl _, fun t ht => (by cases ht), fun x _ h => h⟩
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
    have key : ∀ (s1 : GenSf TM), IntW axe s1 s' T → StOK s1 → s1.g.cond = s.g.cond → s.g.bo ≤ s1.g.bo →
        s.g.re ≤ s1.g.re → s1.soft = s.soft →
        (∀ l, l < s.g.bo → l ≠ t.o → HoonMap.get s1.sofp l = HoonMap.get s.sofp l) →
        (∀ z ∈ t.nregs, z < s1.g.re ∧ (s.g.re ≤ z ∨ z ∈ t.regs)) →
        (∀ x, NoDef s x → (x ∈ t.nregs ∨ (x < s.g.re ∧ x ∉ t.regs) ∨ s1.g.re ≤ x) → NoDef s1 x) →
        s.g.re ≤ s'.g.re ∧ (∀ t' ∈ t :: T, ∀ z ∈ t'.nregs, z < s'.g.re ∧ (s.g.re ≤ z ∨ z ∈ t'.regs)) ∧
        ∀ x, (x ∈ (t :: T).flatMap Wst.nregs ∨ (x < s.g.re ∧ x ∉ (t :: T).flatMap Wst.regs) ∨ s'.g.re ≤ x) →
          NoDef s x → NoDef s' x := by
      intro s1 rest hok1 hc1 hb1 hr1 hso1 hsp hreg1 hstep
      obtain ⟨hr2, rNT, ndT⟩ := IntW.nodef T rest hok1 nd2 (fun x hx => Nat.lt_of_lt_of_le (hlt2 x hx) hr1)
        (fun x hx => by rw [hc1]; exact hnc2 x hx)
        (fun t' ht' => Nat.lt_of_lt_of_le (hT t' (List.mem_cons_of_mem _ ht')) hb1) hl2
        (fun t' ht' hs => hpc t' (List.mem_cons_of_mem _ ht') (by
          rw [← hsp t'.o (hT t' (List.mem_cons_of_mem _ ht'))
            (fun e => hl1 (by rw [← e]; exact List.mem_map.2 ⟨t', ht', rfl⟩))]
          exact hs))
        (fun t' ht' o' c hc => hPl t' (List.mem_cons_of_mem _ ht') o' c (by rw [← hso1]; exact hc))
        (fun t' ht' => by rw [hso1]; exact hNb t' (List.mem_cons_of_mem _ ht'))
      refine ⟨Nat.le_trans hr1 hr2, fun t' ht' z hz => ?_, fun x hx hN => ?_⟩
      · rcases List.mem_cons.1 ht' with rfl | ht'
        · exact ⟨Nat.lt_of_lt_of_le (hreg1 z hz).1 hr2, (hreg1 z hz).2⟩
        · exact ⟨(rNT t' ht' z hz).1, (rNT t' ht' z hz).2.imp_left (fun h => Nat.le_trans hr1 h)⟩
      · have hx' : x ∈ t.nregs ++ T.flatMap Wst.nregs ∨ (x < s.g.re ∧ x ∉ t.regs ++ T.flatMap Wst.regs) ∨
            s'.g.re ≤ x := hx
        rcases hx' with hx' | hx' | hx'
        · rcases List.mem_append.1 hx' with h | h
          · refine ndT x (Or.inr (Or.inl ⟨(hreg1 x h).1, fun hxT => ?_⟩)) (hstep x hN (Or.inl h))
            rcases (hreg1 x h).2 with h2 | h2
            · have := hlt2 x hxT; omega
            · exact nd3 x h2 x hxT rfl
          · refine ndT x (Or.inl h) (hstep x hN ?_)
            obtain ⟨t2, ht2, hx2⟩ := List.mem_flatMap.1 h
            rcases (rNT t2 ht2 x hx2).2 with h2 | h2
            · exact Or.inr (Or.inr h2)
            · have h3 : x ∈ T.flatMap Wst.regs := List.mem_flatMap.2 ⟨t2, ht2, h2⟩
              exact Or.inr (Or.inl ⟨hlt2 x h3, fun hxt => nd3 x hxt x h3 rfl⟩)
        · have h1 := hx'.1
          refine ndT x (Or.inr (Or.inl ⟨by omega, fun hxT => hx'.2 (List.mem_append_right _ hxT)⟩))
            (hstep x hN (Or.inr (Or.inl ⟨hx'.1, fun hxt => hx'.2 (List.mem_append_left _ hxt)⟩)))
        · exact ndT x (Or.inr (Or.inr hx')) (hstep x hN (Or.inr (Or.inr (by omega))))
    cases M with
    | @blk _ _ gb o sur sh st hs ts _ hn step hh ht rest =>
      obtain ⟨hok1, hcd, hbo, hre, hrg, hstp⟩ := into_step_nodef hok step nd1 hlt1 hnc1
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
        (fun z hz => ⟨(hrg z (hsub z hz)).1, (hrg z (hsub z hz)).2.symm⟩)
        (fun x hN hx => hstp x hN (hx.imp_left (hsub x)))
    | @lab _ s1 _ e bh bt _ hl step rest =>
      have hnl : noLax e.sure.ned = true :=
        hpc (⟨e.o, e.sure, entKeys bh, entKeys bt⟩ : Wst) (by simp) hl
      obtain ⟨p, hp, hok1, hso, hcd, hbo, hre, _, hsp, _, _, _, hrg, _, _, _⟩ :=
        softInto_st step hok hnl nd1 hlt1 hnc1
      have enr : (⟨e.o, e.sure, entKeys bh, entKeys bt⟩ : Wst).nregs =
          (bh ++ bt).flatMap (fun b => flattenNeed b.sure.ned) := by
        simp [Wst.nregs, entKeys, List.flatMap_append, List.flatMap_map]
      exact key s1 rest hok1 hcd hbo hre hso hsp (fun z hz => by
          rw [enr] at hz
          obtain ⟨b, hb, hzb⟩ := List.mem_flatMap.1 hz
          exact ⟨(hrg b hb z hzb).1, ((hrg b hb z hzb).2).symm⟩)
        (fun x hN hx => softInto_nodef step hok hnl nd1 hlt1 hnc1 hN (hx.imp_left (fun h => by rw [← enr]; exact h)))

set_option maxHeartbeats 1600000 in
/-- **(DEFS) and (ONCE) of `+into`**: the ops define registers of the need that is edited and new registers,
and none of the registers of the two needs handed back. -/
theorem into_defs {axe : Nat} {s s' : GenSf TM} {nex : NextL LS} {hed tel : Lazy LS} {o : Nat}
    (h : intoLS nex axe s = some ((hed, tel, o), s')) (hok : StOK s) (G : GoalN s nex.laz nex.th)
    (hlax : laxOK nex.laz = true) (hkeys : KeysOK nex.laz) (hSP : SoftPiece s nex.laz) :
    Defs s s' (fun x => x ∈ lazyRegs nex.laz) ∧ ∀ x ∈ lazyRegs hed ++ lazyRegs tel, NoDef s' x := by
  obtain ⟨rfl, T, M, k1, k2, k3⟩ := intoLS_intW h hok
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
  obtain ⟨hreM, rN, nD⟩ := IntW.nodef ((⟨s.g.bo, nex.laz.sure, [(s.g.bo, hed.sure)], [(s.g.bo, tel.sure)]⟩ : Wst) :: T) (s := hopS s nex.th) M hok1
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
  refine ⟨fun x hx hn hN => nD x (Or.inr (Or.inl ⟨hx, fun hm => hn (by rw [← hTr]; exact hm)⟩)) (hN0 x hN),
    fun x hx => ?_⟩
  have hm := hPerm.mem_iff.1 hx
  refine nD x (Or.inl hm) (hN0 x ?_)
  obtain ⟨t, ht, hxt⟩ := List.mem_flatMap.1 hm
  rcases (rN t ht x hxt).2 with h2 | h2
  · exact NoDef.of_ge hok h2
  · exact G.once x (by rw [← hTr]; exact List.mem_flatMap.2 ⟨t, ht, h2⟩)

end Formalization.SkaModel.RunSpec
