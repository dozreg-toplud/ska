import lemmas.RunS.RunKernSoft
import lemmas.RunS.RunFamNames

/-! # (QUIET) across `+kern` and `+kerf` (track RN1, thirty-eighth run, Fable 5.2)

The leaves of the frame of the NAMES of a call (`Names`, `RunFamNames.lean`) at `+kern` and `+kerf`: a register
below `re-gen` that is quiet at a block `ep` and is none of the goal's need stays quiet there, when `ep` is no
block of an entry of the need.  The proofs follow those of `kern_unusedS` and `kerf_unusedS`
(`RunKernSoft.lean`), with (QUIET) in place of "occurs nowhere". -/

set_option maxRecDepth 8000

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.Raw.SectCountCheck
open Formalization.Compiler (TreapMap)
open Lazy

/-- The gate of `+kern` at a soft label keeps a register that is quiet at a block and is neither `r` nor of the
recorded need. -/
theorem Quiet.ask {s s' : GenSf TM} {r n oL : Nat} {ned' : Need} {sp : SoftPart} (hok : StOK s)
    (hn : s.g.re ≤ n) (hrlt : r < s.g.re)
    (hs' : s' = ⟨{ s.g with re := n }, s.soft, HoonMap.del s.sofp oL⟩ ∨
      ∃ tag node pre c, HoonMap.get s.soft sp.o = some c ∧
        s' = ⟨{ s.g with re := n + 1, cond := HoonMap.put s.g.cond n (r, tag) },
          HoonMap.put s.soft sp.o { c with req := (n, ned', node, pre) :: c.req }, HoonMap.del s.sofp oL⟩)
    {ep x : Nat} (hx : x < s.g.re) (hxr : x ≠ r) (hxn : x ∉ flattenNeed ned') (h : Quiet s ep x) : Quiet s' ep x := by
  rcases hs' with rfl | ⟨tag, node, pre, c, hc, rfl⟩
  · exact ⟨fun y b hb => h.blk y b hb, fun b hb => h.epi b hb, h.nprox, fun k e hk => h.ndef k e hk, fun y e' he' => h.call y e' he'⟩
  · have hd := hok.nodrop
    -- the proxy
    have s1 : Step s.g { s.g with re := n } (fun _ => False) (fun _ => True) := step_reN s.g hd n hn _ _
    have ok1 : GOK ({ s.g with re := n } : Gen TM) := s1.ok hok.gok
    have s2 : Step ({ s.g with re := n } : Gen TM)
        ({ s.g with re := n + 1, cond := HoonMap.put s.g.cond n (r, tag) } : Gen TM) (fun _ => False)
        (fun _ => True) :=
      step_proxy ({ s.g with re := n } : Gen TM) ok1 r (show r < n by omega) tag (fun _ => False) (fun _ => True)
        trivial
    have st := s1.trans s2 (fun _ _ h => h)
    have okm : StOK (⟨{ s.g with re := n + 1, cond := HoonMap.put s.g.cond n (r, tag) }, s.soft, s.sofp⟩ :
        GenSf TM) := st.okS s rfl hok (fun _ _ hx => hx.elim)
    have hU : ∀ y, HoonMap.get (unpM ({ s.g with re := n + 1, cond := HoonMap.put s.g.cond n (r, tag) } : Gen TM)) y =
        HoonMap.get (unpM s.g) y := by
      intro y
      by_cases hy : y < s.g.bo
      · exact st.frameU hok.gok y hy (fun hx => hx)
      · rw [hok.unpM_none (Nat.le_of_not_lt hy)]
        exact okm.unpM_none (Nat.le_of_not_lt hy)
    have hun : ∀ z, z < s.g.re → unproxy (HoonMap.put s.g.cond n (r, tag)) z = unproxy s.g.cond z := fun z hz =>
      unproxy_congr (by rw [HoonMap.get_put, if_neg (by omega)])
    refine ⟨fun y b hb hy hm => h.blk y b (by rw [← hU]; exact hb) hy hm,
      fun b hb hm => h.epi b (by rw [← hU]; exact hb) hm, ?_, fun k e hk he => ?_, fun y e' he' => ?_⟩
    · show HoonMap.get (HoonMap.put s.g.cond n (r, tag)) x = none
      rw [HoonMap.get_put, if_neg (by omega)]; exact h.nprox
    · have hk' : HoonMap.get (HoonMap.put s.g.cond n (r, tag)) k = some e := hk
      rw [HoonMap.get_put] at hk'
      by_cases hkn : k = n
      · rw [if_pos hkn] at hk'; cases hk'
        exact hxr he.symm
      · rw [if_neg hkn] at hk'; exact h.ndef k e hk' he
    · have he'' : HoonMap.get (HoonMap.put s.soft sp.o { c with req := (n, ned', node, pre) :: c.req }) y =
          some e' := he'
      rw [HoonMap.get_put] at he''
      by_cases hy : y = sp.o
      · rw [if_pos hy] at he''
        cases he''
        obtain ⟨a, b, c0⟩ := h.call sp.o c hc
        refine ⟨a, b, fun q hq => ?_⟩
        rcases List.mem_cons.1 hq with rfl | hq
        · refine ⟨?_, hxn⟩
          show unproxy (HoonMap.put s.g.cond n (r, tag)) n ≠ x
          have e : unproxy (HoonMap.put s.g.cond n (r, tag)) n = r := by
            unfold unproxy; rw [HoonMap.get_put, if_pos rfl]
          rw [e]; exact fun e' => hxr e'.symm
        · refine ⟨?_, (c0 q hq).2⟩
          show unproxy (HoonMap.put s.g.cond n (r, tag)) q.1 ≠ x
          rw [hun q.1 (hok.soft.req sp.o c hc q hq).1]; exact (c0 q hq).1
      · rw [if_neg hy] at he''
        obtain ⟨a, b, c0⟩ := h.call y e' he''
        refine ⟨a, b, fun q hq => ⟨?_, (c0 q hq).2⟩⟩
        show unproxy (HoonMap.put s.g.cond n (r, tag)) q.1 ≠ x
        rw [hun q.1 (hok.soft.req y e' he'' q hq).1]; exact (c0 q hq).1

/-- The gate of `+kern` at any entry keeps a register that is quiet at a block, no block of the entry, and is neither `r` nor of the entry's
need. -/
theorem Quiet.atKernGateS {r o oL : Nat} {sur : Sure LS} {s s' : GenSf TM} (hok : StOK s)
    (hg : kernGateS r o oL sur s = some ((), s')) (hrlt : r < s.g.re)
    (hrc : HoonMap.get s.g.cond r = none)
    (hsreg : ∀ y ∈ flattenNeed sur.ned, y < s.g.re ∧ HoonMap.get s.g.cond y = none)
    (hnd : (flattenNeed sur.ned).Nodup) (hB : HoonMap.get s.sofp oL = none → oL < s.g.bo)
    {ep x : Nat} (hep : ep < s.g.bo) (hne : HoonMap.get s.sofp oL = none → oL ≠ ep) (hx : x < s.g.re) (hxr : x ≠ r)
    (hxs : x ∉ flattenNeed sur.ned) (h : Quiet s ep x) : Quiet s' ep x := by
  cases hp : HoonMap.get s.sofp oL with
  | none =>
    obtain ⟨e1, e2, hg0⟩ := twin_kernGate (D := fun z => z = oL) r o oL sur rfl s () s' hg
      (fun z hz => by rw [hz]; exact hp)
    obtain ⟨st, U⟩ := kernGate_use hg0 hok.gok hrlt hrc (hB hp) hsreg hnd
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
    obtain ⟨n, ned', hn, hreg', hs'⟩ := kernGateS_soft hg hp hok hnd (fun z hz => (hsreg z hz).1)
    exact Quiet.ask hok hn hrlt hs' hx hxr (fun hm => (hreg' x hm).elim hxs (fun h2 => by omega)) h

/-- The walk of `+kern` over the entries keeps a register that is quiet at a block, no block of an entry, and is neither `r` nor of the need
of an entry. -/
theorem Quiet.atKernWalkS (r o : Nat) (v : Noun) {ep x : Nat} (hxr : x ≠ r) :
    ∀ (es : List (LazyEnt LS)) (s s' : GenSf TM),
    StOK s → walkEntsS (kernGateS r o) es s = some ((), s') →
    (r < s.g.re ∧ HoonMap.get s.g.cond r = none) →
    WalkPre r s.g (es.map fun e => ⟨e.o, e.sure, v, whole⟩) →
    (∀ x e, HoonMap.get s.soft x = some e → ∀ y ∈ flattenNeed e.ned, y < s.g.re) →
    (es.map (·.o)).Nodup → KernPre0 s es → x < s.g.re → (∀ e ∈ es, x ∉ flattenNeed e.sure.ned) →
    ep < s.g.bo → (∀ e ∈ es, e.o ≠ ep) → Quiet s ep x → Quiet s' ep x
  | [], s, s', _, hw, _, _, _, _, _, _, _, _, _, hu => by
    have h' : some ((), s) = some ((), s') := hw
    cases h'
    exact hu
  | e :: rest, s, s', hok, hwk, hJ, hw, hcal, hnd, pre, hx, hxe, hep, hne, hu => by
    simp only [walkEntsS] at hwk
    obtain ⟨u1, s1, h1, h2⟩ := bind_some hwk
    have hw' : WalkPre r s.g ([(⟨e.o, e.sure, v, whole⟩ : Req)] ++ rest.map fun e => ⟨e.o, e.sure, v, whole⟩) := hw
    have hme : e ∈ e :: rest := List.mem_cons_self ..
    obtain ⟨⟨K1, R1, w1⟩, hJ1⟩ := kern_gateS r o v e.o e.sure s s1 h1 hJ hw'.left hcal
    have hcal1 : ∀ x e, HoonMap.get s1.soft x = some e → ∀ y ∈ flattenNeed e.ned, y < s1.g.re := by
      intro x e1 he1 y hy
      obtain ⟨e0, he0, rfl⟩ := w1.soft_some he1
      exact Nat.lt_of_lt_of_le (hcal x e0 he0 y hy) w1.re_le
    rw [List.map_cons, List.nodup_cons] at hnd
    have hone : ∀ q ∈ [(⟨e.o, e.sure, v, whole⟩ : Req)], q.o = e.o := fun q hq => by
      rw [List.mem_singleton.1 hq]
    -- the state behind the gate is well formed
    have ok1 : StOK s1 := w1.ok hok
      ⟨fun o' c hc _ => w1.nil _ (filter_o_nil (fun q hq => by
          rw [hone q hq]; exact (pre.own e hme o' c hc).2.1)),
        noPl2_of_nil w1.nil (fun q hq => by rw [hone q hq]; exact pre.nb e hme)⟩
    -- the registers of the entries
    have hsreg : ∀ e' ∈ e :: rest, ∀ y ∈ flattenNeed e'.sure.ned,
        y < r ∧ HoonMap.get s.g.cond y = none := by
      intro e' he' y hy
      have hm : y ∈ regsOf ((e :: rest).map fun e => (⟨e.o, e.sure, v, whole⟩ : Req)) :=
        mem_regsOf.2 ⟨⟨e'.o, e'.sure, v, whole⟩, List.mem_map.2 ⟨e', he', rfl⟩, hy⟩
      exact ⟨hw.lt y hm, hw.nc y hm⟩
    have hndp : (flattenNeed e.sure.ned).Nodup := by simpa [regsOf] using hw'.left.nodup
    have u1 := Quiet.atKernGateS hok h1 hJ.1 hJ.2
      (fun y hy => ⟨Nat.lt_trans (hsreg e hme y hy).1 hJ.1, (hsreg e hme y hy).2⟩) hndp (pre.blk e hme) hep (fun _ => hne e hme) hx hxr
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
    exact Quiet.atKernWalkS r o v hxr rest s1 s' ok1 h2 hJ1 (hw'.nextS w1) hcal1 hnd.2 pre1
      (Nat.lt_of_lt_of_le hx w1.re_le) (fun e' he' => hxe e' (List.mem_cons_of_mem _ he')) (by rw [w1.bo]; exact hep)
      (fun e' he' => hne e' (List.mem_cons_of_mem _ he')) u1

/-- **`+kern` keeps a register that is quiet at a block** other than `o`, no block of an entry, and is none of the goal's need. -/
theorem kern_quietS {s s' : GenSf TM} {o : Nat} {laz : Lazy LS} {r : Nat}
    (hk : kernS o laz s = some (r, s')) (hok : StOK s) (hG : GoalN s laz (jmp0 o)) (hkeys : KeysOK laz)
    (hOo : Own s o) {ep x : Nat} (hx : x < s.g.re) (hxl : x ∉ lazyRegs laz) (hep : ep < s.g.bo) (hoe : o ≠ ep)
    (hne : ∀ e ∈ laz.ents, e.o ≠ ep) (hu : Quiet s ep x) : Quiet s' ep x := by
  obtain ⟨bt, hbt, hpar⟩ := hG.th_blk
  have hbt : HoonMap.get (unpM s.g) o = some bt := hbt
  have hno : HoonMap.get s.sofp o = none := hok.not_label (by rw [hbt]; rfl)
  have hso : HoonMap.get s.soft o = none := hG.th_soft
  have hk' : walkLazyS (kernGateS s.g.re o) o laz ⟨{ s.g with re := s.g.re + 1 }, s.soft, s.sofp⟩ = some ((), s') ∧
      r = s.g.re := by
    unfold kernS at hk
    obtain ⟨r', s1, e1, hk⟩ := bind_some hk
    obtain ⟨g1, e1', hs1⟩ := liftS_some e1
    have e1'' : some (s.g.re, ({ s.g with re := s.g.re + 1 } : Gen TM)) = some (r', g1) := e1'
    cases e1''
    rw [hs1] at hk
    obtain ⟨sx, s2, eg, hk⟩ := bind_some hk
    have eg' : some ((⟨{ s.g with re := s.g.re + 1 }, s.soft, s.sofp⟩ : GenSf TM),
        (⟨{ s.g with re := s.g.re + 1 }, s.soft, s.sofp⟩ : GenSf TM)) = some (sx, s2) := eg
    cases eg'
    rw [if_neg (by show ¬ s.g.drop = true; rw [hok.nodrop]; simp)] at hk
    obtain ⟨u, s3, hw, hp⟩ := bind_some hk
    have hp' : some (s.g.re, s3) = some (r, s') := hp
    cases hp'
    exact ⟨hw, rfl⟩
  obtain ⟨hw, rfl⟩ := hk'
  have hok1 : StOK (⟨{ s.g with re := s.g.re + 1 }, s.soft, s.sofp⟩ : GenSf TM) :=
    StOK_prep hok (Prep.re s.g _ (Nat.le_succ _)) (fun _ p hp => by cases hp) (NoPl.nil _)
  have hregs : regsOf (about (A 0) o laz whole) = lazyRegs laz := regsOf_about _ _ laz whole
  have hJ : s.g.re < s.g.re + 1 ∧ HoonMap.get s.g.cond s.g.re = none :=
    ⟨Nat.lt_succ_self _, cond_none_of_ge hok (Nat.le_refl _)⟩
  have hwp : WalkPre s.g.re ({ s.g with re := s.g.re + 1 } : Gen TM) (about (A 0) o laz whole) :=
    ⟨hok.nodrop, Nat.le_succ _, by rw [hregs]; exact hG.nodup, by rw [hregs]; exact hG.regs,
      fun x e h => Nat.lt_succ_of_lt (hok.cond x e h).1, by rw [hregs]; exact hG.ncond⟩
  have hcal : ∀ x e, HoonMap.get s.soft x = some e → ∀ y ∈ flattenNeed e.ned, y < s.g.re + 1 :=
    fun x e he y hy => Nat.lt_succ_of_lt ((hok.soft.regs x e he).1 y hy)
  -- the head gate, then the entries
  unfold walkLazyS at hw
  obtain ⟨u, s1, h1, h2⟩ := bind_some hw
  have hw' : WalkPre s.g.re ({ s.g with re := s.g.re + 1 } : Gen TM)
      ([(⟨o, laz.sure, A 0, whole⟩ : Req)] ++ laz.ents.map fun e => ⟨e.o, e.sure, A 0, whole⟩) := hwp
  obtain ⟨⟨K1, R1, w1⟩, hJ1⟩ := kern_gateS s.g.re o (A 0) o laz.sure _ s1 h1 hJ hw'.left hcal
  have hcal1 : ∀ x e, HoonMap.get s1.soft x = some e → ∀ y ∈ flattenNeed e.ned, y < s1.g.re := by
    intro x e1 he1 y hy
    obtain ⟨e0, he0, rfl⟩ := w1.soft_some he1
    exact Nat.lt_of_lt_of_le (hcal x e0 he0 y hy) w1.re_le
  have hk2 : ((laz.ents.map fun e => (⟨e.o, e.sure, A 0, whole⟩ : Req)).map (·.o)).Nodup := hkeys
  rw [List.map_map] at hk2
  have hone : ∀ q ∈ [(⟨o, laz.sure, A 0, whole⟩ : Req)], q.o = o := fun q hq => by
    rw [List.mem_singleton.1 hq]
  have ok1 : StOK s1 := w1.ok hok1
    ⟨fun o' c hc _ => w1.nil _ (filter_o_nil (fun q hq => by
        rw [hone q hq]; exact (hOo o' c hc).2.1)),
      noPl2_of_nil w1.nil (fun q hq => by rw [hone q hq]; exact hso)⟩
  have hsure : ∀ y ∈ flattenNeed laz.sure.ned, y < s.g.re ∧ HoonMap.get s.g.cond y = none := fun y hy =>
    ⟨hG.regs y (mem_lazyRegs.2 (Or.inl hy)), hG.ncond y (mem_lazyRegs.2 (Or.inl hy))⟩
  have hent : ∀ e ∈ laz.ents, (⟨e.o, e.sure, A 0, whole⟩ : Req) ∈ entries (A 0) laz whole := fun e he =>
    List.mem_map.2 ⟨e, he, rfl⟩
  have hereg : ∀ e ∈ laz.ents, ∀ y ∈ flattenNeed e.sure.ned, y < s.g.re := fun e he y hy =>
    hG.regs y (mem_lazyRegs.2 (Or.inr ⟨_, hent e he, hy⟩))
  have hndp : (flattenNeed laz.sure.ned).Nodup := by simpa [regsOf] using hw'.left.nodup
  have u1 := Quiet.atKernGateS hok1 h1 hJ.1 hJ.2
    (fun y hy => ⟨Nat.lt_succ_of_lt (hsure y hy).1, (hsure y hy).2⟩) hndp (fun _ => hG.th_lt hok)
    hep (fun _ => hoe) (Nat.lt_succ_of_lt hx) (Nat.ne_of_lt hx) (fun hm => hxl (mem_lazyRegs.2 (Or.inl hm)))
    (Quiet.reSet.1 hu)
  have hsp0 : ∀ e ∈ laz.ents, HoonMap.get s1.sofp e.o = none → HoonMap.get s.sofp e.o = none := fun e he hp => by
    have h := w1.sofp e.o
    rw [hp] at h
    split at h
    · rename_i hm
      rw [List.map_singleton, List.mem_singleton] at hm
      have hm' : e.o = o := hm
      rw [hm']; exact hno
    · exact h.symm
  have pre1 : KernPre0 s1 laz.ents :=
    ⟨fun e he x c1 hc1 => by
        obtain ⟨c0, hc0, rfl⟩ := w1.soft_some hc1
        exact hG.own.ent _ (hent e he) x c0 hc0,
      fun e he => by
        rw [w1.soft]
        have h : HoonMap.get s.soft e.o = none := EntAt.soft_none hok (hG.ent _ (hent e he))
        show (HoonMap.get s.soft e.o).map _ = none
        rw [h]; rfl,
      fun e he hp => by
        have hp0 := hsp0 e he hp
        rw [w1.bo]
        rcases hG.ent _ (hent e he) with ⟨hb, _⟩ | hl
        · exact unpM_lt hok hb
        · have hl' : (HoonMap.get s.sofp e.o).isSome = true := hl
          rw [hp0] at hl'; cases hl'⟩
  exact Quiet.atKernWalkS s.g.re o (A 0) (Nat.ne_of_lt hx) laz.ents s1 s' ok1 h2 hJ1 (hw'.nextS w1) hcal1 hk2
    pre1 (Nat.lt_of_lt_of_le (Nat.lt_succ_of_lt hx) w1.re_le)
    (fun e he hm => hxl (mem_lazyRegs.2 (Or.inr ⟨_, hent e he, hm⟩))) (by rw [w1.bo]; exact hep) hne u1

/-- **`+kerf` keeps a register that is quiet at a block**, no block of an entry of the goal's need, and is none
of the goal's need. -/
theorem kerf_quietS {s s' : GenSf TM} {laz : Lazy LS} {th : Jmp} {o r : Nat}
    (h : kerfS ⟨laz, th⟩ s = some ((o, r), s')) (hok : StOK s)
    (hG : GoalN s laz th) (hkeys : KeysOK laz) {ep x : Nat} (hx : x < s.g.re) (hxl : x ∉ lazyRegs laz)
    (hep : ep < s.g.bo) (hne : ∀ e ∈ laz.ents, e.o ≠ ep) (hu : Quiet s ep x) : Quiet s' ep x := by
  have hk : kernS s.g.bo laz (hopS s th) = some (r, s') ∧ o = s.g.bo := by
    unfold kerfS at h
    obtain ⟨o', s1, he, h⟩ := bind_some h
    rw [emit_eq s _ hok.nodrop] at he
    cases he
    obtain ⟨r', s2, hk, h⟩ := bind_some h
    have h' : some ((s.g.bo, r'), s2) = some ((o, r), s') := h
    cases h'
    exact ⟨hk, rfl⟩
  obtain ⟨hk, rfl⟩ := hk
  obtain ⟨bt, hbt, hpar⟩ := hG.th_blk
  have ht : th.there < s.g.bo := unpM_lt hok (by rw [hbt]; rfl)
  have hok1 : StOK (hopS s th) :=
    StOK_emit hok _ (by simp [finTargets]; exact ht) (by simp [Opt.blockDefs])
      (by simp [Opt.finRegs, Opt.jmpRegs, hG.th_args]) (by simp [finTargets]; exact hG.th_soft)
  have U1 : ∀ x, HoonMap.get (unpM (hopS s th).g) x =
      if x = s.g.bo then some (renBlob (unproxy s.g.cond) ⟨[], [], Termin.hop th⟩)
      else HoonMap.get (unpM s.g) x := get_unpM_emitS s _
  have old1 : ∀ x, (HoonMap.get (unpM s.g) x).isSome = true →
      HoonMap.get (unpM (hopS s th).g) x = HoonMap.get (unpM s.g) x := fun x hx => by
    rw [U1, if_neg (Nat.ne_of_lt (unpM_lt hok hx))]
  have hG1 : GoalN (hopS s th) laz (jmp0 s.g.bo) :=
    ⟨rfl, ⟨_, by show HoonMap.get (unpM (hopS s th).g) s.g.bo = _; rw [U1, if_pos rfl], rfl⟩,
      hok.soft_none (Nat.le_refl _),
      fun q hq => (hG.ent q hq).imp (fun h => ⟨by rw [old1 _ h.1]; exact h.1, h.2⟩) (fun h => h),
      hG.regs, hG.nodup, hG.ncond, hG.once.emit _ (by simp [Opt.blockDefs]),
      ⟨fun _ => (Own.of_ge hok (Nat.le_refl _)).same rfl, fun q hq => (hG.own.ent q hq).same rfl⟩⟩
  have hu1 : Quiet (hopS s th) ep x := hu.emit hok hep _ (by
    simp [bregs, renBlob, renFin, Opt.finRegs, Opt.jmpRegs, renJmp, hG.th_args])
  exact kern_quietS hk hok1 hG1 hkeys ((Own.of_ge hok (Nat.le_refl _)).same rfl) hx hxl (Nat.lt_succ_of_lt hep)
    (Nat.ne_of_gt hep) hne hu1

end Formalization.SkaModel.RunSpec

open Formalization.SkaModel.RunSpec in
#print axioms kern_quietS
open Formalization.SkaModel.RunSpec in
#print axioms kerf_quietS
