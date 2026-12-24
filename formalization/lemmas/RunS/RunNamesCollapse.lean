import lemmas.RunS.RunCollapse
import lemmas.RunS.RunKernSoft

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]
variable {blQ : Type} {blT : Formalization.SkaModel.Frame → blQ} {blO : Formalization.SkaModel.Frame → Formalization.SkaModel.Frame} {blG : Formalization.SkaModel.Trace → Prop} [Formalization.SkaModel.RunSpec.BlurAt blT blO blG]

/-! # (QUIET) across the walk of `+collapse-lazy-atom` (track RN1, thirty-eighth run, Fable 5.2)

The leaves of the frame of the NAMES of a call (`Names`, `RunFamNames.lean`) at the walk of
`+collapse-lazy-atom`.  The gate at the head is at the block handed back, which may be the goal's target and so
the block `ep` itself (the epilogue block of a deferred `%mean`): its ops go in front of the block
(`collapseGate_use`), so the last op of the block stays the last. -/

set_option maxRecDepth 8000

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.Raw.SectCountCheck
open Formalization.Compiler (TreapMap)
open Lazy

/-- The gate of `+collapse-lazy-atom` at any entry keeps a register that is quiet at a block, no block of the
entry, and is neither `r` nor of the entry's need. -/
theorem Quiet.atCollapseGateS {r o oL : Nat} {sur : Sure LS} {s s' : GenSf TM} (hok : StOK s)
    (hg : collapseGateS r o oL sur s = some ((), s')) (hrlt : r < s.g.re)
    (hrc : HoonMap.get s.g.cond r = none)
    (hsreg : ∀ y ∈ flattenNeed sur.ned, y < s.g.re ∧ HoonMap.get s.g.cond y = none)
    (hnd : (flattenNeed sur.ned).Nodup) (hB : HoonMap.get s.sofp oL = none → oL < s.g.bo)
    {ep x : Nat} (hep : ep < s.g.bo) (hne : HoonMap.get s.sofp oL = none → oL ≠ ep) (hx : x < s.g.re)
    (hxr : x ≠ r) (hxs : x ∉ flattenNeed sur.ned) (h : Quiet s ep x) : Quiet s' ep x := by
  cases hp : HoonMap.get s.sofp oL with
  | none =>
    obtain ⟨e1, e2, hg0⟩ := twin_collapseGate (D := fun z => z = oL) r o oL sur rfl s () s' hg
      (fun z hz => by rw [hz]; exact hp)
    obtain ⟨st, U, _⟩ := collapseGate_use hg0 hok.gok hrlt hrc (hB hp) hsreg hnd
    have fa := Quiet.use hok st U hx (fun hP => hP.elim hxr hxs) (hne hp) hep h
    have es : (⟨s'.g, s.soft, s.sofp⟩ : GenSf TM) = s' := by
      cases s' with
      | mk g1 a b =>
        have e1' : a = s.soft := e1
        have e2' : b = s.sofp := e2
        subst e1' e2'; rfl
    rw [es] at fa
    exact fa
  | some sp =>
    obtain ⟨n, ned', hn, hreg', hs'⟩ := collapseGateS_soft hg hp hok hnd (fun z hz => (hsreg z hz).1)
    exact Quiet.ask hok hn hrlt hrc hs' hx hxr (fun hm => (hreg' x hm).elim hxs (fun h2 => by omega)) h

/-- The gate of `+collapse-lazy-atom` at the head `[[%this r] lok]`, at the block handed back, keeps a register
that is quiet at ANY block and is not `r`: the ops of the gate go in front of the block and name `r` and new
registers. -/
theorem Quiet.atCollapseHeadS {r o : Nat} {lok : LS} {s s' : GenSf TM} (hok : StOK s)
    (hg : collapseGateS r o o ⟨Need.this r, lok⟩ s = some ((), s')) (hrlt : r < s.g.re)
    (hrc : HoonMap.get s.g.cond r = none) (hno : HoonMap.get s.sofp o = none)
    (hob : ∃ b, HoonMap.get (unpM s.g) o = some b) {ep x : Nat} (hxr : x ≠ r) (hx : x < s.g.re)
    (h : Quiet s ep x) : Quiet s' ep x := by
  obtain ⟨b0, hb0⟩ := hob
  have ho : o < s.g.bo := hok.gok.unp_lt hb0
  obtain ⟨e1, e2, hg0⟩ := twin_collapseGate (D := fun x => x = o) r o o ⟨Need.this r, lok⟩ rfl s () s' hg
    (fun x hx => by rw [hx]; exact hno)
  obtain ⟨st, U, hbo, hcond, K, hK, hKr⟩ := collapseGate_use hg0 hok.gok hrlt hrc ho
    (fun y hy => by
      have e : y = r := by simpa [flattenNeed] using hy
      rw [e]; exact ⟨hrlt, hrc⟩) (by simp [flattenNeed])
  have ok' : GOK s'.g := st.ok hok.gok
  refine h.prep (sb := s') hok e1 (hcond rfl) (K := fun y => if y = o then K else []) (fun y => ?_)
    (fun y p hp hm => ?_)
  · by_cases hy : y = o
    · subst hy
      rw [hb0, hK b0 hb0, if_pos rfl]; rfl
    · rw [if_neg hy]
      by_cases hlt : y < s.g.bo
      · rw [st.frameU hok.gok y hlt hy]
        cases HoonMap.get (unpM s.g) y <;> rfl
      · have h1 : HoonMap.get (unpM s.g) y = none := by
          cases e : HoonMap.get (unpM s.g) y with
          | none => rfl
          | some b => exact absurd (hok.gok.unp_lt e) hlt
        have h2 : HoonMap.get (unpM s'.g) y = none := by
          cases e : HoonMap.get (unpM s'.g) y with
          | none => rfl
          | some b => exact absurd (by have := ok'.unp_lt e; omega) hlt
        rw [h1, h2]; rfl
  · have hp' : p ∈ (if y = o then K else []) := hp
    by_cases hy : y = o
    · rw [if_pos hy] at hp'
      rcases hKr p hp' x hm with h1 | h1 | h1
      · omega
      · exact hxr h1
      · have e : x = r := by simpa [flattenNeed] using h1
        exact hxr e
    · rw [if_neg hy] at hp'; cases hp'

/-- The walk of `+collapse-lazy-atom` over the entries keeps a register that is quiet at a block, no block of an entry, and is neither `r` nor of the need
of an entry. -/
theorem Quiet.atCollapseWalkS (N r o : Nat) {ep x : Nat} (hxr : x ≠ r) :
    ∀ (es : List (LazyEnt LS)) (s s' : GenSf TM),
    StOK s → walkEntsS (collapseGateS r o) es s = some ((), s') →
    (r < s.g.re ∧ HoonMap.get s.g.cond r = none) →
    WalkPre N s.g (es.map fun e => ⟨e.o, e.sure, A 0, whole⟩) →
    (∀ e ∈ es, r ∉ flattenNeed e.sure.ned) →
    (es.map (·.o)).Nodup → KernPre0 s es → x < s.g.re → (∀ e ∈ es, x ∉ flattenNeed e.sure.ned) →
    ep < s.g.bo → (∀ e ∈ es, e.o ≠ ep) → Quiet s ep x → Quiet s' ep x
  | [], s, s', _, hw, _, _, _, _, _, _, _, _, _, hu => by
    have h' : some ((), s) = some ((), s') := hw
    cases h'
    exact hu
  | e :: rest, s, s', hok, hwk, hJ, hw, hrn, hnd, pre, hx, hxe, hep, hne, hu => by
    simp only [walkEntsS] at hwk
    obtain ⟨u1, s1, h1, h2⟩ := bind_some hwk
    have hw' : WalkPre N s.g ([(⟨e.o, e.sure, A 0, whole⟩ : Req)] ++
        rest.map fun e => ⟨e.o, e.sure, A 0, whole⟩) := hw
    have hme : e ∈ e :: rest := List.mem_cons_self ..
    haveI : Formalization.SkaModel.Comp.LibAt Formalization.SkaModel.Comp.libRow := ⟨⟩
    obtain ⟨⟨K1, R1, w1, _, _⟩, hJ1⟩ := collapse_gateS N r o 0 e.o e.sure s s1 h1 hJ hw'.left (hrn e hme)
    rw [List.map_cons, List.nodup_cons] at hnd
    have hone : ∀ q ∈ [(⟨e.o, e.sure, A 0, whole⟩ : Req)], q.o = e.o := fun q hq => by
      rw [List.mem_singleton.1 hq]
    -- the state behind the gate is well formed
    have ok1 : StOK s1 := w1.ok hok
      ⟨fun o' c hc => ⟨w1.nil _ (filter_o_nil (fun q hq => by
          rw [hone q hq]; exact (pre.own e hme o' c hc).2.1)), w1.nil _ (filter_o_nil (fun q hq => by
          rw [hone q hq]; exact (pre.own e hme o' c hc).1))⟩,
        noPl2_of_nil w1.nil (fun q hq => by rw [hone q hq]; exact pre.nb e hme)⟩
    -- the registers of the entries
    have hsreg : ∀ e' ∈ e :: rest, ∀ y ∈ flattenNeed e'.sure.ned,
        y < s.g.re ∧ HoonMap.get s.g.cond y = none := by
      intro e' he' y hy
      have hm : y ∈ regsOf ((e :: rest).map fun e => (⟨e.o, e.sure, A 0, whole⟩ : Req)) :=
        mem_regsOf.2 ⟨⟨e'.o, e'.sure, A 0, whole⟩, List.mem_map.2 ⟨e', he', rfl⟩, hy⟩
      exact ⟨Nat.lt_of_lt_of_le (hw.lt y hm) hw.re, hw.nc y hm⟩
    have hndp : (flattenNeed e.sure.ned).Nodup := by simpa [regsOf] using hw'.left.nodup
    have u1 := Quiet.atCollapseGateS hok h1 hJ.1 hJ.2 (hsreg e hme) hndp (pre.blk e hme) hep (fun _ => hne e hme) hx hxr
      (hxe e hme) hu
    have hsp : ∀ e' ∈ rest, HoonMap.get s1.sofp e'.o = HoonMap.get s.sofp e'.o := fun e' he' => by
      rw [w1.sofp, if_neg (fun hm => by
        rw [List.map_singleton, List.mem_singleton] at hm
        have hm' : e'.o = e.o := hm
        exact hnd.1 (hm' ▸ List.mem_map_of_mem he'))]
    have pre1 : KernPre0 s1 rest :=
      ⟨fun e' he' x c1 hc1 => by
          obtain ⟨c0, hc0, rfl⟩ := w1.soft_some hc1
          exact pre.own e' (List.mem_cons_of_mem _ he') x c0 hc0,
        fun e' he' => by
          rw [w1.soft, pre.nb e' (List.mem_cons_of_mem _ he')]; rfl,
        fun e' he' hp => by
          rw [w1.bo]
          exact pre.blk e' (List.mem_cons_of_mem _ he') (by rw [← hsp e' he']; exact hp)⟩
    exact Quiet.atCollapseWalkS N r o hxr rest s1 s' ok1 h2 hJ1 (hw'.nextS w1)
      (fun e' he' => hrn e' (List.mem_cons_of_mem _ he')) hnd.2 pre1
      (Nat.lt_of_lt_of_le hx w1.re_le) (fun e' he' => hxe e' (List.mem_cons_of_mem _ he')) (by rw [w1.bo]; exact hep)
      (fun e' he' => hne e' (List.mem_cons_of_mem _ he')) u1

/-- **The walk of `+collapse-lazy-atom` keeps a register that is quiet at a block**: the gate at the head
`[[%this r] lok]` at the block `o` (which may be the block `ep`: its ops go in front), then the entries, none at
`ep`; the register is not `r` and none of the needs of the entries. -/
theorem collapse_walk_quiet {s s' : GenSf TM} {r o : Nat} {lok : LS} {ents : List (LazyEnt LS)}
    (hw : walkLazyS (collapseGateS r o) o ⟨⟨Need.this r, lok⟩, ents⟩ s = some ((), s'))
    (hok : StOK s) (hJ : r < s.g.re ∧ HoonMap.get s.g.cond r = none)
    (hwp : WalkPre s.g.re s.g (about (A 0) o ⟨⟨Need.this r, lok⟩, ents⟩ whole))
    (hkeys : KeysOK ⟨⟨Need.this r, lok⟩, ents⟩)
    (hob : ∃ b, HoonMap.get (unpM s.g) o = some b) (hso : HoonMap.get s.soft o = none)
    (hO : Own s o ∨ ∀ m, (fillReq m ⟨o, ⟨Need.this r, lok⟩, A 0, whole⟩).isSome = true)
    (pre : KernPre0 s ents) {ep x : Nat} (hx : x < s.g.re) (hxr : x ≠ r)
    (hxe : ∀ e ∈ ents, x ∉ flattenNeed e.sure.ned) (hep : ep < s.g.bo) (hne : ∀ e ∈ ents, e.o ≠ ep)
    (hu : Quiet s ep x) : Quiet s' ep x := by
  haveI : Formalization.SkaModel.Comp.LibAt Formalization.SkaModel.Comp.libRow := ⟨⟩
  have hno : HoonMap.get s.sofp o = none := hok.not_label (by obtain ⟨b, hb⟩ := hob; rw [hb]; rfl)
  unfold walkLazyS at hw
  obtain ⟨u, s1, h1, h2⟩ := bind_some hw
  have hw' : WalkPre s.g.re s.g ([(⟨o, ⟨Need.this r, lok⟩, A 0, whole⟩ : Req)] ++
      ents.map fun e => ⟨e.o, e.sure, A 0, whole⟩) := hwp
  obtain ⟨e1, e2, hk⟩ := twin_collapseGate (D := fun x => x = o) r o o ⟨Need.this r, lok⟩ rfl s () s1 h1
    (fun x hx => by rw [hx]; exact hno)
  obtain ⟨⟨K1, wk, a1, n1⟩, hJ1⟩ := collapse_gate_head s.g.re r o 0 lok s.g s1.g hk hJ hw'.left
  have es : s1 = ⟨s1.g, s.soft, s.sofp⟩ := by
    cases s1; simp only at e1 e2; subst e1; subst e2; rfl
  have w1 : WkS s.g.re (fun a => read r a = some (A 0)) (fun x => x ≠ o) s s1
      [⟨o, ⟨Need.this r, lok⟩, A 0, whole⟩] K1 (fun _ => []) := by
    rw [es]
    exact WkS.of_wk wk (fun q hq => by rw [List.mem_singleton] at hq; subst hq; exact hno)
  have hk' : ((ents.map fun e => (⟨e.o, e.sure, A 0, whole⟩ : Req)).map (·.o)).Nodup := hkeys
  rw [List.map_map] at hk'
  have hrE : ∀ e ∈ ents, r ∉ flattenNeed e.sure.ned := fun e he =>
    hw'.apart _ (List.mem_singleton.2 rfl) ⟨e.o, e.sure, A 0, whole⟩ (List.mem_map_of_mem he) r
      (by simp [flattenNeed])
  have hone : ∀ q ∈ [(⟨o, ⟨Need.this r, lok⟩, A 0, whole⟩ : Req)], q.o = o := fun q hq => by
    rw [List.mem_singleton.1 hq]
  have ok1 : StOK s1 := w1.ok hok
    ⟨fun o' c hc => hO.elim
        (fun hOo => ⟨w1.nil _ (filter_o_nil (fun q hq => by rw [hone q hq]; exact (hOo o' c hc).2.1)),
          w1.nil _ (filter_o_nil (fun q hq => by rw [hone q hq]; exact (hOo o' c hc).1))⟩)
        (fun hall => ⟨n1 hall _, n1 hall _⟩),
      noPl2_of_nil w1.nil (fun q hq => by rw [hone q hq]; exact hso)⟩
  have u1 := Quiet.atCollapseHeadS hok h1 hJ.1 hJ.2 hno hob hxr hx hu
  have e1' : s1.soft = s.soft := e1
  have e2' : s1.sofp = s.sofp := e2
  have pre1 : KernPre0 s1 ents :=
    ⟨fun e he x c hc => pre.own e he x c (by rw [← e1']; exact hc),
      fun e he => by rw [e1']; exact pre.nb e he,
      fun e he hp => by rw [w1.bo]; exact pre.blk e he (by rw [← e2']; exact hp)⟩
  exact Quiet.atCollapseWalkS s.g.re r o hxr ents s1 s' ok1 h2 hJ1 (hw'.nextS w1) hrE hk' pre1
    (Nat.lt_of_lt_of_le hx w1.re_le) hxe (by rw [w1.bo]; exact hep) hne u1

end Formalization.SkaModel.RunSpec

open Formalization.SkaModel.RunSpec in
#print axioms collapse_walk_quiet
