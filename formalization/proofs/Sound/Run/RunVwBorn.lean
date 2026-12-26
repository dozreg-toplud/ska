import proofs.Sound.Run.RunBorn
import proofs.Sound.Run.RunVwSix

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# The view across the birth of a soft call

`bornS s1 B c region` (`RunBorn.lean`) is the state after the block `B` of a call, `+soft-new` and
`+soft-bond`: above the old blocks stand the call block at `bo-gen`, `last` at `bo-gen + 1`, the block of the
bond at `bo-gen + 2` and the head at `bo-gen + 3`, three hops in a row down to the call block; the record of the
call sits at the block of the bond with the head `bo-gen + 3`, and `bo-gen + 4` is the one new soft label.

`CallExtX` says nothing of what the new blocks read or define, so the view clauses across the birth are stated over
the concrete state:

* **`VwG.born`**: between the side `(E, out, ga)` before and the side `(eb :: E, bo-gen + 3, gb)` behind, where
  `eb` is the born entry, an entry at the new soft label.  In the view behind the head ends with the fills of
  the registers of `eb`, so they are not live at the head; a read of the call block is of `gb` or of `eb`; a
  register of `ga` is of `gb`, of `eb`, or defined by the call block.

The side behind in another order of its entries is `VwG.congrB` of `RunVwRide.lean`.

Contents: `BornVw.sofpKeyLt`, `BornVw.rawOld`, `BornVw.home`, `BornVw.homeOld`, `BornVw.viewOld`,
`BornVw.viewNew`, `BornVw.newJmp`, `BornVw.liveNone`, `BornVw.liveFillHop`, `BornVw.liveCall`,
`BornVw.liveOld`, `BornVw.defB`, `VwG.born`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization.SkaModel.Total

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.RunSpec
open Formalization.Compiler (TreapMap)
open Formalization.SkaModel.Opt (getJmps blockDefs aliasDst aliasReads finRegs)
open Formalization.SkaModel.Opt (ReadAt)
open Lazy

namespace BornVw

/-! ## 1. The born state below `bo-gen` -/

/-- The call of a soft label is at a block below `bo-gen`. -/
theorem sofpKeyLt {s : GenSf TM} (hok : StOK s) {l : Nat} {p : SoftPart} (hp : HoonMap.get s.sofp l = some p) :
    p.o < s.g.bo := by
  have := hok.sofp l p hp
  cases he : HoonMap.get s.soft p.o with
  | none => rw [he] at this; cases this
  | some e => exact hok.key_lt he

variable {s1 : GenSf TM} {B : Blob} {c : SoftCall} {region : List Nat} {Fl : List (LazyEnt LS)} {eb : LazyEnt LS}

theorem rawOld {k : Nat} (hk : k < s1.g.bo) :
    HoonMap.get (bornS s1 B c region).g.blocks k = HoonMap.get s1.g.blocks k := by
  rw [bornS_blocks, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]

/-- The born entry is homed at the new head. -/
theorem home (hl : eb.o = s1.g.bo + 4) : softHome (bornS s1 B c region) eb.o = some (s1.g.bo + 3) := by
  unfold softHome
  rw [hl, bornS_sofp, ite_eq_left rfl]
  show (HoonMap.get (bornS s1 B c region).soft (s1.g.bo + 2)).map (·.head) = _
  rw [bornS_soft, ite_eq_left rfl]
  rfl

/-- An old label has the home it had. -/
theorem homeOld (hok : StOK s1) {l : Nat} (h : l < s1.g.bo) :
    softHome (bornS s1 B c region) l = softHome s1 l := by
  unfold softHome
  rw [bornS_sofp, ite_eq_right (by omega)]
  cases hp : HoonMap.get s1.sofp l with
  | none => rfl
  | some p =>
    have hlt : p.o < s1.g.bo := sofpKeyLt hok hp
    show (HoonMap.get (bornS s1 B c region).soft p.o).map (·.head) = (HoonMap.get s1.soft p.o).map (·.head)
    rw [bornS_soft, ite_eq_right (by omega), ite_eq_right (by omega)]

/-- **The view at an old block is the same**, with the born entry among the entries behind. -/
theorem viewOld (hok : StOK s1) (hok3 : StOK (bornS s1 B c region)) (hl : eb.o = s1.g.bo + 4)
    (hF : FlightOK s1 Fl) {k : Nat} (hk : k < s1.g.bo) :
    viewE (eb :: Fl) (bornS s1 B c region) k = viewE Fl s1 k :=
  viewE_oldAt (E := [eb]) hok hok3 (by rw [get_unpM, get_unpM, rawOld hk]; rfl)
    (fun o ho => by rw [bornS_soft, ite_eq_right (by omega), ite_eq_right (by omega)])
    (fun l hl' => by rw [bornS_sofp, ite_eq_right (by omega)]) (fun x _ => rfl)
    (fun e he => by rw [List.mem_singleton.1 he, hl]; omega)
    (fun e he p hp => by
      rw [List.mem_singleton.1 he, hl, bornS_sofp, ite_eq_left rfl] at hp
      cases hp
      exact Nat.le_add_right _ _) hF hk

/-- **The view at a new block**: the raw block with proxies read as their bases, and behind its body the fills
of the born entry when the block is the head. -/
theorem viewNew (hok : StOK s1) (hq : c.req = []) (hl : eb.o = s1.g.bo + 4) (hF : FlightOK s1 Fl)
    {k : Nat} {b0 : Blob} (hk0 : k ≠ 0) (hk : s1.g.bo ≤ k)
    (hraw : HoonMap.get (bornS s1 B c region).g.blocks k = some b0) :
    ∃ fl : List Nat, viewE (eb :: Fl) (bornS s1 B c region) k = some ⟨b0.par.map (unproxy s1.g.cond),
        b0.body.map (renPole (unproxy s1.g.cond)) ++ fillOps fl, renFin (unproxy s1.g.cond) b0.fin⟩ ∧
      (k ≠ s1.g.bo + 3 → fl = []) ∧ (k = s1.g.bo + 3 → ∀ x, x ∈ fl ↔ x ∈ flattenNeed eb.sure.ned) := by
  have hreq : reqOps (bornS s1 B c region).soft k = [] := reqOps_nil_req (fun o c' hc' hh => by
    rw [bornS_soft] at hc'
    by_cases h2 : o = s1.g.bo + 2
    · rw [ite_eq_left h2] at hc'
      cases hc'
      exact hq
    · rw [ite_eq_right h2] at hc'
      by_cases h0 : o = s1.g.bo
      · rw [ite_eq_left h0] at hc'; cases hc'
      · rw [ite_eq_right h0] at hc'
        have := hok.head_lt hc'
        omega)
  have hown : entOwnL (eb :: Fl) (bornS s1 B c region) k = [] := by
    refine List.eq_nil_iff_forall_not_mem.2 (fun x hx => ?_)
    obtain ⟨e, he, a, a2, _⟩ := mem_entOwnL.1 hx
    rcases List.mem_cons.1 he with h | h
    · rw [h, home hl] at a; cases a
    · have := hF e h
      omega
  have hsoft : ∀ x, x ∈ entSoftL (eb :: Fl) (bornS s1 B c region) k →
      k = s1.g.bo + 3 ∧ x ∈ flattenNeed eb.sure.ned := by
    intro x hx
    obtain ⟨e, he, a, hxe⟩ := mem_entSoftL.1 hx
    rcases List.mem_cons.1 he with h | h
    · rw [h, home hl] at a
      rw [h] at hxe
      exact ⟨(Option.some.inj a).symm, hxe⟩
    · exfalso
      rw [homeOld hok (hF e h)] at a
      obtain ⟨p, c', _, hc', hk'⟩ := softHome_someK a
      have := hok.head_lt hc'
      omega
  refine ⟨entSoftL (eb :: Fl) (bornS s1 B c region) k, ?_, fun hne => ?_, fun he x => ⟨fun hx => (hsoft x hx).2,
    fun hx => ?_⟩⟩
  · rw [viewE_ne _ _ hk0, hraw, hreq, hown]
    simp [fillOps]
    exact ⟨fun _ _ => rfl, fun _ _ => rfl, rfl⟩
  · exact List.eq_nil_iff_forall_not_mem.2 (fun x hx => hne (hsoft x hx).1)
  · exact mem_entSoftL.2 ⟨eb, List.mem_cons_self .., by rw [he]; exact home hl, hx⟩

/-- A jump of a new block passes nothing and does not go to the head. -/
theorem newJmp {body : List Pole} {fin : Termin} {out : Nat} (hok : StOK s1)
    (hfin : ∀ j ∈ getJmps fin, j = jmp0 out ∧ out < s1.g.bo) {y : Nat} {b0 : Blob} (hy : s1.g.bo ≤ y)
    (hb0 : HoonMap.get (bornS s1 ⟨[], body, fin⟩ c region).g.blocks y = some b0) :
    ∀ j0 ∈ getJmps b0.fin, j0.args = [] ∧ j0.there ≠ s1.g.bo + 3 := by
  intro j0 hj0
  have hop : ∀ t : Nat, t < s1.g.bo + 3 → b0 = RunSpec.hopB t → j0.args = [] ∧ j0.there ≠ s1.g.bo + 3 := by
    intro t ht e
    rw [e] at hj0
    have e0 : j0 = jmp0 t := by simpa [RunSpec.hopB, getJmps] using hj0
    rw [e0]
    exact ⟨rfl, by show t ≠ s1.g.bo + 3; omega⟩
  rw [bornS_blocks] at hb0
  by_cases h3 : y = s1.g.bo + 3
  · rw [ite_eq_left h3] at hb0
    exact hop _ (by omega) (Option.some.inj hb0).symm
  · rw [ite_eq_right h3] at hb0
    by_cases h2 : y = s1.g.bo + 2
    · rw [ite_eq_left h2] at hb0
      exact hop _ (by omega) (Option.some.inj hb0).symm
    · rw [ite_eq_right h2] at hb0
      by_cases h1 : y = s1.g.bo + 1
      · rw [ite_eq_left h1] at hb0
        exact hop _ (by omega) (Option.some.inj hb0).symm
      · rw [ite_eq_right h1] at hb0
        by_cases h0 : y = s1.g.bo
        · rw [ite_eq_left h0] at hb0
          have e := (Option.some.inj hb0).symm
          rw [e] at hj0
          obtain ⟨e0, hlt⟩ := hfin j0 hj0
          rw [e0]
          exact ⟨rfl, by show out ≠ s1.g.bo + 3; omega⟩
        · rw [ite_eq_right h0] at hb0
          exact absurd (hok.lab _ _ hb0).1 (Nat.not_lt.2 hy)

/-! ## 2. What is live at a block with fills behind its body -/

theorem liveNone {G : BG} {k r : Nat} (h : G k = none) : ¬ Live G k r := by
  intro hl
  cases hl with
  | read hb _ _ _ => rw [h] at hb; cases hb
  | edge hb _ _ _ => rw [h] at hb; cases hb

/-- What is live at a block of fills that hops to `t`: no filled register, and live at `t`. -/
theorem liveFillHop {G : BG} {k t r : Nat} {u : Nat → Nat} {fl : List Nat}
    (hv : G k = some ⟨[], fillOps fl, renFin u (Termin.hop (jmp0 t))⟩) (h : Live G k r) :
    r ∉ fl ∧ Live G t r := by
  rcases Live.inv h hv with ⟨i, hr, _, _⟩ | ⟨j', hj', hl, hd⟩
  · exfalso
    rcases readAt_iff.1 hr with ⟨op, hop, hro⟩ | ⟨_, hrf⟩
    · rw [fillOps_reads (List.mem_of_getElem? hop)] at hro
      cases hro
    · have hrf' : r ∈ finRegs (renFin u (Termin.hop (jmp0 t))) := hrf
      rw [finRegs_renFin] at hrf'
      obtain ⟨x, hx, _⟩ := List.mem_map.1 hrf'
      cases (mem_hopRegs (a := []) hx)
  · have hj2 : j' ∈ getJmps (renFin u (Termin.hop (jmp0 t))) := hj'
    have ej : j'.there = t := by simpa [finTargets, jmp0] using renFin_tgt hj2
    rw [ej] at hl
    refine ⟨fun hm => hd ?_, hl⟩
    show r ∈ ([] : List Nat) ++ (fillOps fl).filterMap aliasDst
    rw [List.nil_append, fillOps_dst]
    exact hm

/-- What is live at the call block: a read of an op, a read of the terminator, or live at the target of a jump
and defined by no op. -/
theorem liveCall {G : BG} {k r : Nat} {u : Nat → Nat} {body : List Pole} {fin : Termin}
    (hv : G k = some ⟨[], body.map (renPole u) ++ fillOps [], renFin u fin⟩) (h : Live G k r) :
    (∃ op ∈ body, r ∈ aliasReads (renPole u op)) ∨ r ∈ finRegs (renFin u fin) ∨
      ∃ j ∈ getJmps fin, Live G j.there r ∧ ¬ ∃ op ∈ body, aliasDst (renPole u op) = some r := by
  rcases Live.inv h hv with ⟨i, hr, _, _⟩ | ⟨j', hj', hl, hd⟩
  · rcases readAt_iff.1 hr with ⟨op, hop, hro⟩ | ⟨_, hrf⟩
    · have hm : op ∈ body.map (renPole u) ++ fillOps [] := List.mem_of_getElem? hop
      rcases List.mem_append.1 hm with h1 | h1
      · obtain ⟨op0, h0, e⟩ := List.mem_map.1 h1
        rw [← e] at hro
        exact Or.inl ⟨op0, h0, hro⟩
      · simp [fillOps] at h1
    · exact Or.inr (Or.inl hrf)
  · have hj2 : j' ∈ getJmps (renFin u fin) := hj'
    rw [getJmps_ren] at hj2
    obtain ⟨j0, hj0, e⟩ := List.mem_map.1 hj2
    have ej : j'.there = j0.there := by rw [← e]; rfl
    rw [ej] at hl
    refine Or.inr (Or.inr ⟨j0, hj0, hl, fun ⟨op, hop, hdst⟩ => hd ?_⟩)
    show r ∈ ([] : List Nat) ++ (body.map (renPole u) ++ fillOps []).filterMap aliasDst
    rw [List.nil_append]
    exact List.mem_filterMap.2 ⟨renPole u op, List.mem_append_left _ (List.mem_map.2 ⟨op, hop, rfl⟩), hdst⟩

/-- What is live at an old block behind was live there before. -/
theorem liveOld (hok : StOK s1) (hok3 : StOK (bornS s1 B c region)) (hl : eb.o = s1.g.bo + 4)
    (hF : FlightOK s1 Fl) {k r : Nat} (hk : k < s1.g.bo)
    (h : Live (viewE (eb :: Fl) (bornS s1 B c region)) k r) : Live (viewE Fl s1) k r :=
  (Live.under (G := viewE Fl s1) (G' := viewE (eb :: Fl) (bornS s1 B c region)) (T := fun x => s1.g.bo ≤ x)
    (fun k' hk' => viewOld hok hok3 hl hF (Nat.lt_of_not_le hk'))
    (fun x hx hg => absurd (viewE_from_lt hok.lab hg hk) (Nat.not_lt.2 hx))).1 h

/-- A definition at or below an old block is one of the view before. -/
theorem defB (hok : StOK s1) (hok3 : StOK (bornS s1 B c region)) (hl : eb.o = s1.g.bo + 4)
    (hF : FlightOK s1 Fl) {x r : Nat} (hd : DefB (viewE (eb :: Fl) (bornS s1 B c region)) x r)
    (hx : x < s1.g.bo) : DefB (viewE Fl s1) x r :=
  defB_under (fun k b' hk hb' => ⟨b', by rw [← viewOld hok hok3 hl hF hk]; exact hb', rfl, fun r h => h⟩)
    (fun k b j hb hj => by
      obtain ⟨b0, hb0, hjj⟩ := viewE_viewOf _ s1 hb
      exact (hok.lab _ _ hb0).2 _ (hjj j hj)) hd hx

end BornVw

/-! ## 3. The law -/

/-- **The three view clauses across the birth of a soft call**, between the side before (the entries `E`, the
target `out` where the call goes on, the registers `ga`) and the side behind (the born entry `eb` at the new
soft label and the entries `E`, the head of the call, the registers `gb`).  A register that the call block
reads, through the proxies, is of `gb` or of the born entry (`hrd`); a register of `ga` is of `gb`, of the born
entry, or defined by an op of the call block (`hga`); the record has no request (`hq`); a jump of the call
block is `%hop` to `out` without arguments (`hfin`; a tail call has none).

Each premise is needed, by hand-built states: without `hrd` a register that the call
block reads is live at the head and on no side; without `hga` and with an empty call block a register of `ga`
live at `out` is live at the head; a request at birth is read at the end of the head; an entry of the name of
`eb` at an old label is filled at an old block behind only. -/
theorem VwG.born {s1 : GenSf TM} {body : List Pole} {fin : Termin} {out : Nat} {c : SoftCall}
    {region : List Nat} {E : List (LazyEnt LS)} {eb : LazyEnt LS} {ga gb : List Nat}
    (hok : StOK s1) (hok3 : StOK (bornS s1 ⟨[], body, fin⟩ c region))
    (hfin : ∀ j ∈ getJmps fin, j = jmp0 out ∧ out < s1.g.bo)
    (hq : c.req = []) (hE : ∀ e ∈ E, e.o < s1.g.bo) (hl : eb.o = s1.g.bo + 4)
    (hrd : ∀ r, (∃ op ∈ body, r ∈ aliasReads (renPole (unproxy s1.g.cond) op)) ∨
        r ∈ finRegs (renFin (unproxy s1.g.cond) fin) → r ∈ gb ∨ r ∈ flattenNeed eb.sure.ned)
    (hga : ∀ r ∈ ga, r ∈ gb ∨ r ∈ flattenNeed eb.sure.ned ∨
        ∃ op ∈ body, aliasDst (renPole (unproxy s1.g.cond) op) = some r) :
    VwG s1 (bornS s1 ⟨[], body, fin⟩ c region) E out ga (eb :: E) (s1.g.bo + 3) gb := by
  have hFl : ∀ {F : List (LazyEnt LS)}, FlightOK s1 F → FlightOK s1 (E ++ F) := fun hF e he =>
    (List.mem_append.1 he).elim (hE e) (hF e)
  have raw3 : HoonMap.get (bornS s1 ⟨[], body, fin⟩ c region).g.blocks (s1.g.bo + 3) =
      some ⟨[], [], Termin.hop (jmp0 (s1.g.bo + 2))⟩ := by rw [bornS_blocks, ite_eq_left rfl]; rfl
  have raw2 : HoonMap.get (bornS s1 ⟨[], body, fin⟩ c region).g.blocks (s1.g.bo + 2) =
      some ⟨[], [], Termin.hop (jmp0 (s1.g.bo + 1))⟩ := by
    rw [bornS_blocks, ite_eq_right (by omega), ite_eq_left rfl]; rfl
  have raw1 : HoonMap.get (bornS s1 ⟨[], body, fin⟩ c region).g.blocks (s1.g.bo + 1) =
      some ⟨[], [], Termin.hop (jmp0 s1.g.bo)⟩ := by
    rw [bornS_blocks, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl]; rfl
  have raw0 : HoonMap.get (bornS s1 ⟨[], body, fin⟩ c region).g.blocks s1.g.bo = some ⟨[], body, fin⟩ := by
    rw [bornS_blocks, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl]
  have hnj : ∀ y b0, HoonMap.get (bornS s1 ⟨[], body, fin⟩ c region).g.blocks y = some b0 →
      s1.g.bo + 3 ∉ finTargets b0.fin := by
    intro y b0 hb0 hm
    rcases Nat.lt_or_ge y s1.g.bo with hy | hy
    · rw [BornVw.rawOld hy] at hb0
      have := (hok.lab _ _ hb0).2 _ hm
      omega
    · rw [finTargets_getJmps] at hm
      obtain ⟨j0, hj0, e⟩ := List.mem_map.1 hm
      exact (BornVw.newJmp hok hfin hy hb0 j0 hj0).2 e
  -- the new half of `src` is free: no block jumps to the new target, which is no block of a bond
  have hso3 : HoonMap.get (bornS s1 ⟨[], body, fin⟩ c region).soft (s1.g.bo + 3) = none := by
    rw [bornS_soft, ite_eq_right (by omega), ite_eq_right (by omega)]
    exact hok.soft_none (by omega)
  -- (REQ-NP): the born record has no request, the old records and the proxies are the same
  have hnp : ReqNP s1 → ReqNP (bornS s1 ⟨[], body, fin⟩ c region) := fun h o c' hc' q hq' z hz => by
    rw [bornS_soft] at hc'
    by_cases h2 : o = s1.g.bo + 2
    · rw [ite_eq_left h2] at hc'
      cases hc'
      have hq2 : q ∈ c.req := hq'
      rw [hq] at hq2
      cases hq2
    · rw [ite_eq_right h2] at hc'
      by_cases hz' : o = s1.g.bo
      · rw [ite_eq_left hz'] at hc'; cases hc'
      · rw [ite_eq_right hz'] at hc'
        exact h o c' hc' q hq' z hz
  refine ⟨fun F hF hA => ?_, fun F X hF hA hFr hX hND hNS => ⟨?_, ArgNS.of_noJmp hnj _⟩,
    fun F X hF hA hFr hX h0 =>
      ⟨⟨?_, ⟨?_, hnp h0.1.2.2⟩⟩, SrcNS.of_noJmp hnj hso3 _, EntFar.of_noJmp hok3.sofp hnj hso3 _⟩⟩
  · -- (LIVE-REL)
    intro h' hh' r hlive
    rw [List.mem_singleton.1 hh'] at hlive
    have l3 : Live (viewE (eb :: (E ++ F)) (bornS s1 ⟨[], body, fin⟩ c region)) (s1.g.bo + 3) r := hlive
    obtain ⟨fl3, hv3, _, hfl3⟩ := BornVw.viewNew hok hq hl (hFl hF) (by omega) (by omega) raw3
    obtain ⟨hN, l2⟩ := BornVw.liveFillHop hv3 l3
    have hN' : r ∉ flattenNeed eb.sure.ned := fun hm => hN ((hfl3 rfl r).2 hm)
    obtain ⟨fl2, hv2, hfl2, _⟩ := BornVw.viewNew hok hq hl (hFl hF) (by omega) (by omega) raw2
    rw [hfl2 (by omega)] at hv2
    obtain ⟨_, l1⟩ := BornVw.liveFillHop hv2 l2
    obtain ⟨fl1, hv1, hfl1, _⟩ := BornVw.viewNew hok hq hl (hFl hF) (by omega) (by omega) raw1
    rw [hfl1 (by omega)] at hv1
    obtain ⟨_, l0⟩ := BornVw.liveFillHop hv1 l1
    by_cases hb0 : s1.g.bo = 0
    · have hz : viewE (eb :: (E ++ F)) (bornS s1 ⟨[], body, fin⟩ c region) s1.g.bo = none := by
        rw [hb0]; exact viewE_zero _ _
      exact absurd l0 (BornVw.liveNone hz)
    · obtain ⟨fl0, hv0, hfl0, _⟩ := BornVw.viewNew hok hq hl (hFl hF) hb0 (Nat.le_refl _) raw0
      rw [hfl0 (by omega)] at hv0
      have side : r ∈ gb ∨ r ∈ flattenNeed eb.sure.ned → r ∈ gb ∨ (r ∉ ga ∧
          ∃ h ∈ [out], Live (viewE (E ++ F) s1) h r) := fun h => h.elim Or.inl (fun h => absurd h hN')
      rcases BornVw.liveCall hv0 l0 with hop | hf | ⟨j0, hj0, hlo, hnd⟩
      · exact side (hrd r (Or.inl hop))
      · exact side (hrd r (Or.inr hf))
      · obtain ⟨e0, hlt⟩ := hfin j0 hj0
        have ej : j0.there = out := by rw [e0]; rfl
        rw [ej] at hlo
        have hlG := BornVw.liveOld hok hok3 hl (hFl hF) hlt hlo
        by_cases hgb : r ∈ gb
        · exact Or.inl hgb
        · refine Or.inr ⟨fun hm => ?_, out, List.mem_singleton_self _, hlG⟩
          rcases hga r hm with h | h | h
          · exact hgb h
          · exact hN' h
          · exact hnd h
  · -- (ARG-ND)
    intro y b' j hb' hj r hr hd
    have hb1 : viewE (eb :: (E ++ F)) (bornS s1 ⟨[], body, fin⟩ c region) y = some b' := hb'
    rcases Nat.lt_or_ge y s1.g.bo with hy | hy
    · rw [BornVw.viewOld hok hok3 hl (hFl hF) hy] at hb1
      obtain ⟨b0, hb0, hjj⟩ := viewE_viewOf _ s1 hb1
      have hjt : j.there < s1.g.bo := (hok.lab _ _ hb0).2 _ (hjj j hj)
      exact hND y b' j hb1 hj r hr (BornVw.defB hok hok3 hl (hFl hF) hd hjt)
    · by_cases hy0 : y = 0
      · rw [hy0, viewE_zero] at hb1; cases hb1
      · obtain ⟨b0, hb0, _⟩ := viewE_viewOf _ _ hb1
        obtain ⟨fl, hv, _, _⟩ := BornVw.viewNew (eb := eb) hok hq hl (hFl hF) hy0 hy hb0
        rw [hv] at hb1
        have eb' := (Option.some.inj hb1).symm
        rw [eb'] at hj
        have hj2 : j ∈ getJmps (renFin (unproxy s1.g.cond) b0.fin) := hj
        rw [getJmps_ren] at hj2
        obtain ⟨j0, hj0, e⟩ := List.mem_map.1 hj2
        have ha := (BornVw.newJmp hok hfin hy hb0 j0 hj0).1
        rw [← e] at hr
        have hr' : some r ∈ j0.args.map (Option.map (unproxy s1.g.cond)) := hr
        rw [ha] at hr'
        cases hr'
  · -- (SRC-ND)
    intro o c' hc' q hq' hd
    rw [bornS_soft] at hc'
    by_cases h2 : o = s1.g.bo + 2
    · rw [ite_eq_left h2] at hc'
      cases hc'
      have hq2 : q ∈ c.req := hq'
      rw [hq] at hq2
      cases hq2
    · rw [ite_eq_right h2] at hc'
      by_cases hz : o = s1.g.bo
      · rw [ite_eq_left hz] at hc'; cases hc'
      · rw [ite_eq_right hz] at hc'
        exact h0.1.1 o c' hc' q hq' (BornVw.defB hok hok3 hl (hFl hF) hd (hok.key_lt hc'))
  · -- (SRC-AP)
    intro o c' hc' q hq' e he hh
    rw [bornS_soft] at hc'
    by_cases h2 : o = s1.g.bo + 2
    · rw [ite_eq_left h2] at hc'
      cases hc'
      have hq2 : q ∈ c.req := hq'
      rw [hq] at hq2
      cases hq2
    · rw [ite_eq_right h2] at hc'
      by_cases hz : o = s1.g.bo
      · rw [ite_eq_left hz] at hc'; cases hc'
      · rw [ite_eq_right hz] at hc'
        have he' : e ∈ eb :: (E ++ F) := he
        rcases List.mem_cons.1 he' with h1 | h1
        · exfalso
          rw [h1, BornVw.home hl] at hh
          have := hok.head_lt hc'
          have e3 : s1.g.bo + 3 = c'.head := Option.some.inj hh
          omega
        · have hh' : softHome s1 e.o = some c'.head := by
            rw [← BornVw.homeOld (B := ⟨[], body, fin⟩) (c := c) (region := region) hok (hFl hF e h1)]
            exact hh
          exact h0.1.2.1 o c' hc' q hq' e h1 hh'

/-- **`VwG.born` at the birth of the soft call of a deferred `%mean`** (`defer_soft` of `RunMeanSoft.lean`): the
call block is `[%hmp b (registers of sub-ned) body]`, which defines nothing; the registers of `sub-ned`, no
proxies, ride on the side before and are the registers of the born entry behind.  The side behind is in the
order of a pair's tail (`VwN.pairTail`): the entries that ride, then the entry of `softLaz`. -/
theorem VwG.bornMean {s1 : GenSf TM} {b : Bell} {bodyN : Noun} {subNed : Need} {out : Nat} {c : SoftCall}
    {region : List Nat} {E : List (LazyEnt LS)} {g : List Nat}
    (hok : StOK s1)
    (hok3 : StOK (bornS s1 ⟨[], [Pole.hmp b (flattenNeed subNed) bodyN], Termin.hop (jmp0 out)⟩ c region))
    (hout : out < s1.g.bo) (hq : c.req = []) (hE : ∀ e ∈ E, e.o < s1.g.bo)
    (hsc : ∀ r ∈ flattenNeed subNed, HoonMap.get s1.g.cond r = none) :
    VwG s1 (bornS s1 ⟨[], [Pole.hmp b (flattenNeed subNed) bodyN], Termin.hop (jmp0 out)⟩ c region)
      E out (g ++ flattenNeed subNed) (E ++ (softLaz (s1.g.bo + 4) subNed).ents) (s1.g.bo + 3)
      (g ++ flattenNeed (softLaz (s1.g.bo + 4) subNed).sure.ned) := by
  have hrd : ∀ r, (∃ op ∈ [Pole.hmp b (flattenNeed subNed) bodyN],
        r ∈ aliasReads (renPole (unproxy s1.g.cond) op)) ∨
      r ∈ finRegs (renFin (unproxy s1.g.cond) (Termin.hop (jmp0 out))) →
      r ∈ g ∨ r ∈ flattenNeed subNed := by
    intro r hr
    rcases hr with ⟨op, hop, hr⟩ | hr
    · rw [List.mem_singleton.1 hop] at hr
      have hr' : r ∈ (flattenNeed subNed).map (unproxy s1.g.cond) := hr
      obtain ⟨x, hx, e⟩ := List.mem_map.1 hr'
      rw [unproxy_noneK (hsc x hx)] at e
      rw [← e]
      exact Or.inr hx
    · exfalso
      rw [finRegs_renFin] at hr
      obtain ⟨x, hx, _⟩ := List.mem_map.1 hr
      cases (mem_hopRegs (a := []) hx)
  refine (VwG.born (eb := ⟨s1.g.bo + 4, [], ⟨subNed, HoonSet.empty⟩⟩) (gb := g) hok hok3
    (fun j hj => by
      have e : j = jmp0 out := by simpa [getJmps] using hj
      exact ⟨e, hout⟩) hq hE rfl hrd
    (fun r hr => (List.mem_append.1 hr).elim Or.inl (fun h => Or.inr (Or.inl h)))).congrB
    (fun e => ?_) (fun r => ?_)
  · simp [softLaz, or_comm]
  · simp [softLaz, Sure.bunt, flattenNeed]

end Formalization.SkaModel.Total
