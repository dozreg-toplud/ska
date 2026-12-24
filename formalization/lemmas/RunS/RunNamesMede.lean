import lemmas.RunS.RunBlkCelMede
import lemmas.RunS.RunMedeWalk
import lemmas.RunS.RunNamesLeaf

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]
variable {blQ : Type} {blT : Formalization.SkaModel.Frame → blQ} {blO : Formalization.SkaModel.Frame → Formalization.SkaModel.Frame} {blG : Formalization.SkaModel.Trace → Prop} [Formalization.SkaModel.RunSpec.BlurAt blT blO blG]

/-! # The pass of (NAMES): the walk of `+mede` over a need, soft labels included

Track RN1, thirty-eighth run (2026-12-22, Fable 5.2).  The twin of `medeS_fam` for the frame of the names of a
call (`Names`, `RunFamDef.lean`).  The gate at a block is `medeGate_quiet`.  The gate at a soft label (Hoon line
5975) puts immediates in front of the block of the bond of the call, into registers of the entry's need or new
ones, and in front of its head, into new registers, and records requests at the call whose sources are those
new registers and whose needs are of registers of the entry's need or new ones (`GateS`).  So a register that is
not of the need and was quiet at a block stays quiet there.
-/

set_option maxRecDepth 8000

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.Raw.SectCountCheck
open Formalization.Compiler (TreapMap)
open Lazy

/-- **(QUIET) across the gate of `+mede` at an entry at a soft label**, from what the gate leaves (`GateS`). -/
theorem Quiet.atMedeLabel {cal : List Nat} {sur : NeedOrd} {kk : Sock} {T : Taken} {o : Nat} {sp : SoftPart}
    {c : SoftCall} {s s' : GenSf TM} {KB KH : List (Nat × Noun)} {R : List Rec} {ned : Need}
    (G : GateS cal sur kk T o sp c s s' KB KH R (fun x => x ∈ flattenNeed ned ∨ (s.g.re ≤ x ∧ x < s'.g.re)))
    (hok : StOK s) (hc : HoonMap.get s.soft sp.o = some c)
    (hNc : ∀ x ∈ flattenNeed ned, HoonMap.get s.g.cond x = none)
    {ep x : Nat} (hx : x < s.g.re) (hxn : x ∉ flattenNeed ned) (h : Quiet s ep x) : Quiet s' ep x := by
  have hcond : s'.g.cond = s.g.cond := by rw [G.prep.rest]
  have hD : ∀ y, (y ∈ flattenNeed ned ∨ (s.g.re ≤ y ∧ y < s'.g.re)) →
      y ≠ x ∧ HoonMap.get s.g.cond y = none := by
    intro y hy
    rcases hy with hy | hy
    · exact ⟨fun e => hxn (e ▸ hy), hNc y hy⟩
    · exact ⟨by omega, cond_none_of_ge hok hy.1⟩
  have hKr : ∀ y, ∀ p ∈ (if y = sp.o then immOps KB else if y = c.head then immOps KH else []),
      ∀ z ∈ Opt.poleRegs p, z ≠ x ∧ HoonMap.get s.g.cond z = none := by
    intro y p hp z hz
    by_cases h1 : y = sp.o
    · rw [if_pos h1] at hp
      obtain ⟨q, hq, rfl⟩ := poleRegs_immOps hp hz
      exact hD _ (G.kb q hq)
    · rw [if_neg h1] at hp
      by_cases h2 : y = c.head
      · rw [if_pos h2] at hp
        obtain ⟨q, hq, rfl⟩ := poleRegs_immOps hp hz
        exact hD _ (Or.inr (G.kh q hq))
      · rw [if_neg h2] at hp; cases hp
  have hunp := unpM_prep G.prep (fun y p hp z hz => (hKr y p hp z hz).2)
  have h1 : Quiet (⟨s'.g, s.soft, s.sofp⟩ : GenSf TM) ep x :=
    h.prep (sb := ⟨s'.g, s.soft, s.sofp⟩) hok rfl hcond hunp (fun y p hp hm => (hKr y p hp x hm).1 rfl)
  refine h1.ofCalls (sb := s') rfl (fun y e' he' => ?_)
  rw [G.soft] at he'
  by_cases hy : y = sp.o
  · rw [if_pos hy] at he'
    cases he'
    refine Or.inl ⟨c, by rw [hy]; exact hc, rfl, fun hk => ⟨hk, rfl⟩, fun q hq => ?_⟩
    rcases List.mem_append.1 hq with hq | hq
    · obtain ⟨⟨q', hq', e⟩, hr⟩ := G.recs q hq
      refine Or.inr ⟨?_, fun hm => (hD x (hr x hm)).1 rfl⟩
      show unproxy s'.g.cond q.1 ≠ x
      rw [hcond, ← e, unproxy_ge hok (G.kh q' hq').1]
      have := (G.kh q' hq').1
      omega
    · exact Or.inl hq
  · rw [if_neg hy] at he'
    exact Or.inl ⟨e', he', rfl, fun hk => ⟨hk, rfl⟩, fun q hq => Or.inl hq⟩

set_option maxHeartbeats 1600000 in
/-- **(QUIET) across the walk of `+mede`** over entries at blocks (`medeGate_quiet`; the block of such an entry
is excused) and at soft labels (`Quiet.atMedeLabel`). -/
theorem Quiet.atMedeWalkS {N : Nat} (k : Noun) {ep x : Nat} : ∀ (es : List (LazyEnt LS)) (s s' : GenSf TM),
    StOK s → walkEntsS (medeGateS k) es s = some ((), s') →
    WalkPre N s.g (es.map fun e => ⟨e.o, e.sure, k, whole⟩) →
    (∀ e ∈ es, EntM s ⟨e.o, e.sure, k, whole⟩) → (es.map (·.o)).Nodup →
    (∀ e ∈ es, ∀ o c, HoonMap.get s.soft o = some c → c.plain ≠ e.o ∧ c.last ≠ e.o) →
    (∀ e ∈ es, HoonMap.get s.sofp e.o = none → e.o < s.g.bo ∧
      ∀ o' c, HoonMap.get s.soft o' = some c → ¬ HomeB o' c e.o) →
    x < s.g.re → (∀ e ∈ es, x ∉ flattenNeed e.sure.ned) → ep < s.g.bo →
    (∀ e ∈ es, HoonMap.get s.sofp e.o = none → e.o ≠ ep) → Quiet s ep x → Quiet s' ep x
  | [], s, s', _, hwk, _, _, _, _, _, _, _, _, _, hq => by
    simp only [walkEntsS] at hwk
    have h' : some ((), s) = some ((), s') := hwk
    cases h'
    exact hq
  | e :: rest, s, s', hok, hwk, hw, hE, hnd, hpl, pre, hx, hxe, hep, hne, hq => by
    simp only [walkEntsS] at hwk
    obtain ⟨u1, s1, h1, h2⟩ := bind_some hwk
    have hw' : WalkPre N s.g ([(⟨e.o, e.sure, k, whole⟩ : Req)] ++ rest.map fun e => ⟨e.o, e.sure, k, whole⟩) := hw
    have hme : e ∈ e :: rest := List.mem_cons_self ..
    haveI : Formalization.SkaModel.Comp.LibAt Formalization.SkaModel.Comp.libRow := ⟨⟩
    obtain ⟨K1, H1, KB1, R1, w1⟩ := wkM_gate k h1 hok hw'.left (hE e hme)
    rw [List.map_cons, List.nodup_cons] at hnd
    have hno : ∀ q ∈ rest.map (fun e => (⟨e.o, e.sure, k, whole⟩ : Req)),
        q.o ∉ [(⟨e.o, e.sure, k, whole⟩ : Req)].map (·.o) := by
      intro q hq hm
      obtain ⟨e', he', rfl⟩ := List.mem_map.1 hq
      simp only [List.map_cons, List.map_nil, List.mem_singleton] at hm
      exact hnd.1 (by rw [← hm]; exact List.mem_map_of_mem he')
    have ok1 : StOK s1 :=
      w1.ok hok (w1.noPl hok (fun q hq => by cases List.mem_singleton.1 hq; exact hpl e hme))
    -- the registers of the entries
    have hsreg : ∀ e' ∈ e :: rest, ∀ y ∈ flattenNeed e'.sure.ned,
        y < s.g.re ∧ HoonMap.get s.g.cond y = none := by
      intro e' he' y hy
      have hm : y ∈ regsOf ((e :: rest).map fun e => (⟨e.o, e.sure, k, whole⟩ : Req)) :=
        mem_regsOf.2 ⟨⟨e'.o, e'.sure, k, whole⟩, List.mem_map.2 ⟨e', he', rfl⟩, hy⟩
      exact ⟨Nat.lt_of_lt_of_le (hw.lt y hm) hw.re, hw.nc y hm⟩
    have hndp : (flattenNeed e.sure.ned).Nodup := by simpa [regsOf] using hw'.left.nodup
    -- the gate
    have hg1 : Quiet s1 ep x := by
      rcases hE e hme with ⟨hp, _⟩ | ⟨sp, c, hp, hc, hne', hhs, hnl⟩
      · have hp' : HoonMap.get s.sofp e.o = none := hp
        obtain ⟨e1, e2, h0⟩ := twin_medeGate (D := fun y => y = e.o) k e.o e.sure rfl s () s1 h1
          (fun o ho => by rw [ho]; exact hp')
        obtain ⟨b1, b2⟩ := pre e hme hp'
        have G := medeGate_quiet k e.o e.sure s s1.g h0 hok
          ⟨b1, b2, fun y hy => hsreg e hme y hy, hndp⟩ (fun y hy => hy.elim)
        have es : (⟨s1.g, s.soft, s.sofp⟩ : GenSf TM) = s1 := by
          cases s1 with
          | mk g1 a b =>
            have e1' : a = s.soft := e1
            have e2' : b = s.sofp := e2
            subst e1' e2'; rfl
        have a := G.quiet ep x hx (fun h => h.elim (hxe e hme) id) hep (fun h => hne e hme hp' h.symm) hq
        rw [es] at a
        exact a
      · have hp' : HoonMap.get s.sofp e.o = some sp := hp
        obtain ⟨KB, KH, R, g, _⟩ := medeGate_soft [] c.sur c.b.less h1 hok.nodrop hp' hc hne' hnl hndp
          (fun x hx => (hsreg e hme x hx).1) (fun r hr => by cases hr)
        exact Quiet.atMedeLabel g hok hc (fun x hx => (hsreg e hme x hx).2) hx (hxe e hme) hq
    have hsp : ∀ e' ∈ rest, HoonMap.get s1.sofp e'.o = HoonMap.get s.sofp e'.o := fun e' he' => by
      rw [w1.sofp, if_neg (fun hm => by
        rw [List.map_singleton, List.mem_singleton] at hm
        have hm' : e'.o = e.o := hm
        exact hnd.1 (hm' ▸ List.mem_map_of_mem he'))]
    exact Quiet.atMedeWalkS k rest s1 s' ok1 h2 (hw'.nextM w1)
      (fun e' he' => (hE e' (List.mem_cons_of_mem _ he')).next w1 (hno _ (List.mem_map_of_mem he'))) hnd.2
      (fun e' he' => w1.plain_next (hpl e' (List.mem_cons_of_mem _ he')))
      (fun e' he' hp => by
        have hp0 : HoonMap.get s.sofp e'.o = none := by rw [← hsp e' he']; exact hp
        obtain ⟨b1, b2⟩ := pre e' (List.mem_cons_of_mem _ he') hp0
        refine ⟨by rw [w1.bo]; exact b1, fun o' c1 hc1 hh => ?_⟩
        obtain ⟨c0, hc0, rfl⟩ := w1.soft_some hc1
        exact b2 o' c0 hc0 hh)
      (Nat.lt_of_lt_of_le hx w1.re_le) (fun e' he' => hxe e' (List.mem_cons_of_mem _ he'))
      (by rw [w1.bo]; exact hep)
      (fun e' he' hp => hne e' (List.mem_cons_of_mem _ he') (by rw [← hsp e' he']; exact hp)) hg1

/-- **The walk of `+mede` over a need, soft labels included, for (NAMES)** (the twin of `medeS_fam`): the
registers of the need are excused, and the head block and the blocks of the entries. -/
theorem medeS_names {N : Nat} (k : Noun) (o : Nat) (laz : Lazy LS) (s s' : GenSf TM)
    (hw : walkLazyS (medeGateS k) o laz s = some ((), s')) (hok : StOK s)
    (hwp : WalkPre N s.g (about k o laz whole))
    (hE : ∀ q ∈ about k o laz whole, EntM s q) (hnd : ((about k o laz whole).map (·.o)).Nodup)
    (hpl : ∀ q ∈ about k o laz whole, ∀ o' c, HoonMap.get s.soft o' = some c → c.plain ≠ q.o ∧ c.last ≠ q.o)
    (hO : BlkFree s o) (Nf : NeedFam s laz) :
    Names s s' (fun x => x ∈ lazyRegs laz) (fun y => y = o ∨ ∃ q ∈ entries (A 0) laz whole, q.o = y) := by
  intro x ep hx hr hep hE0 hq
  have hmem : ∀ e ∈ (⟨o, default, laz.sure⟩ : LazyEnt LS) :: laz.ents,
      (⟨e.o, e.sure, k, whole⟩ : Req) ∈ about k o laz whole := by
    intro e he
    rcases List.mem_cons.1 he with rfl | he
    · exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (List.mem_map_of_mem he)
  have hnd' : (o :: (laz.ents.map fun e => (⟨e.o, e.sure, k, whole⟩ : Req)).map (·.o)).Nodup := hnd
  rw [List.map_map] at hnd'
  exact Quiet.atMedeWalkS (N := N) k ((⟨o, default, laz.sure⟩ : LazyEnt LS) :: laz.ents) s s' hok hw hwp
    (fun e he => hE _ (hmem e he)) hnd' (fun e he => hpl _ (hmem e he))
    (fun e he hp => by
      rcases List.mem_cons.1 he with rfl | he
      · exact ⟨hO.1, hO.2.2⟩
      · obtain ⟨a, b, c⟩ := Nf.ent e he
        exact ⟨a hp, Own.noHome b c⟩)
    hx (fun e he hm => hr (by
      rcases List.mem_cons.1 he with rfl | he
      · exact mem_lazyRegs.2 (Or.inl hm)
      · exact mem_lazyRegs.2 (Or.inr ⟨⟨e.o, e.sure, A 0, whole⟩, List.mem_map.2 ⟨e, he, rfl⟩, hm⟩)))
    hep (fun e he _ h => hE0 (by
      rcases List.mem_cons.1 he with rfl | he
      · exact Or.inl h.symm
      · exact Or.inr ⟨⟨e.o, e.sure, A 0, whole⟩, List.mem_map.2 ⟨e, he, rfl⟩, h⟩)) hq

end Formalization.SkaModel.RunSpec

open Formalization.SkaModel.RunSpec in
#print axioms medeS_names
