import proofs.Total.GMerge
import proofs.Total.FreeMid
import proofs.Total.SoftStepNoTry

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# `MidN` behind the merge block of a call

`merge_mid`: a state `gM` that is the state `gB` with the block `p = [] [op -> pro] hop out` rewritten to
`[] [op' -> a] hop [a] m` and a new block `m = [mm] [mov mm pro] hop out`, the registers `a` and `mm` new, has
`MidN` when `gB` has it (same entry, same given registers, same ops owed).  The path clauses are `gInv_merge`
(`GMerge.lean`) on the two views; the other clauses are local.

Also the three forms of the call op `softCallP` and what they define, read and name.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization.SkaModel.Total

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.RunSpec
open Formalization.Compiler (TreapMap)
open Formalization.SkaModel.Opt (getJmps blockDefs aliasDst aliasReads finRegs poleRegs jmpRegs)
open Formalization.SkaModel.TotOpt (twoWay)
open Formalization.SkaModel.Opt (ReadAt)

/-! ## The call op -/

theorem softCallP_cases (c : SoftCall) (v : List Nat) (d : Nat) :
    (∃ k, softCallP c v d = Pole.cam c.b v d k) ∨ softCallP c v d = Pole.cal c.b v d ∨
    ∃ n, softCallP c v d = Pole.caf c.b v d n := by
  unfold softCallP
  cases c.key with
  | some k => exact Or.inl ⟨k, rfl⟩
  | none =>
    cases c.rin with
    | none => exact Or.inr (Or.inl rfl)
    | some u => exact Or.inr (Or.inr ⟨_, rfl⟩)

theorem softCallP_dst (c : SoftCall) (v : List Nat) (d : Nat) : aliasDst (softCallP c v d) = some d := by
  rcases softCallP_cases c v d with ⟨k, e⟩ | e | ⟨n, e⟩ <;> rw [e] <;> rfl

theorem softCallP_regs (c : SoftCall) (v : List Nat) (d : Nat) : poleRegs (softCallP c v d) = d :: v := by
  rcases softCallP_cases c v d with ⟨k, e⟩ | e | ⟨n, e⟩ <;> rw [e] <;> rfl

theorem softCallP_reads (c : SoftCall) (v : List Nat) (d : Nat) : aliasReads (softCallP c v d) = v := by
  unfold aliasReads
  rw [softCallP_dst, softCallP_regs]
  simp

theorem softCallP_ren (u : Nat → Nat) (c : SoftCall) (v : List Nat) (d : Nat) :
    renPole u (softCallP c v d) = softCallP c (v.map u) (u d) := by
  unfold softCallP
  cases c.key with
  | some k => rfl
  | none =>
    cases c.rin with
    | none => rfl
    | some r => rfl

/-! ## The view at a block -/

theorem midView_at {g : Comp.Gen TM} {o : Nat} {giv : List Nat} {pre : Nat → List Pole} {k : Nat} (hk : k ≠ 0)
    {par : List Nat} {body : List Pole} {fin : Termin} (hb : HoonMap.get g.blocks k = some ⟨par, body, fin⟩) :
    midView g o giv pre k = some ⟨par.map (unproxy g.cond), body.map (renPole (unproxy g.cond)) ++
      (pre k).map (renPole (unproxy g.cond)), renFin (unproxy g.cond) fin⟩ := by
  simp only [midView_ne0 hk, hb, Option.map_some, List.map_append]

/-! ## The step -/

set_option maxHeartbeats 3200000 in
/-- **The two views at the merge block**: the local facts `MergeExt` of `GMerge.lean`. -/
theorem merge_ext {gB gM : Comp.Gen TM} {ent : Nat} {giv : List Nat} {pre : Nat → List Pole}
    {p m out a mm pro : Nat} {op op' : Pole}
    (hMB : MidN gB ent giv pre)
    (hpB : HoonMap.get gB.blocks p = some ⟨[], [op], Termin.hop (jmp0 out)⟩)
    (hprep : pre p = []) (hprem : pre m = [])
    (hd : aliasDst op = some pro) (hd' : aliasDst op' = some a)
    (hrdU : ∀ r, r ∈ aliasReads (renPole (unproxy gB.cond) op') → r ∈ aliasReads (renPole (unproxy gB.cond) op))
    (hm : HoonMap.get gB.blocks m = none) (hm0 : m ≠ 0) (hp0 : p ≠ 0)
    (hclosed : ∀ x b j, HoonMap.get gB.blocks x = some b → j ∈ getJmps b.fin → j.there ≠ m)
    (hentm : ent ≠ m)
    (ha : gB.re ≤ a) (hmm : gB.re ≤ mm) (hne : a ≠ mm)
    (hpreR : ∀ k, ∀ op ∈ pre k, ∀ x ∈ poleRegs op, x < gB.re)
    (hcond : gM.cond = gB.cond)
    (hblk : ∀ k, HoonMap.get gM.blocks k =
      if k = p then some ⟨[], [op'], Termin.hop ⟨[some a], m⟩⟩
      else if k = m then some ⟨[mm], [Pole.mov mm pro], Termin.hop (jmp0 out)⟩
      else HoonMap.get gB.blocks k) :
    MergeExt (midView gB ent giv pre) (midView gM ent giv pre) 0 p m out a mm pro
      (renPole (unproxy gB.cond) op) (renPole (unproxy gB.cond) op') := by
  have hcN : ∀ r, gB.re ≤ r → HoonMap.get gB.cond r = none := by
    intro r hr
    cases hcn : HoonMap.get gB.cond r with
    | none => rfl
    | some v =>
      have := (hMB.regs.2.2 r v hcn).1
      omega
  have ufix : ∀ r, gB.re ≤ r → unproxy gB.cond r = r := fun r hr => unproxy_fix (hcN r hr)
  have hproD : pro ∈ blockDefs ⟨[], [op], Termin.hop (jmp0 out)⟩ :=
    List.mem_append_right _ (List.mem_filterMap.2 ⟨op, List.mem_cons_self, hd⟩)
  have hproN : HoonMap.get gB.cond pro = none := hMB.proxy.1 p _ hpB pro hproD
  have hprolt : pro < gB.re := hMB.regs.1 p _ hpB pro (List.mem_append_right _ hproD)
  have hupro : unproxy gB.cond pro = pro := unproxy_fix hproN
  have hpm : p ≠ m := fun h => by
    rw [h, hm] at hpB
    cases hpB
  have hdM : blockDefs ⟨[mm], [Pole.mov mm pro], Termin.hop (jmp0 out)⟩ = [mm] ++ [pro] :=
    defs_single (show aliasDst (Pole.mov mm pro) = some pro from rfl)
  have hdP : blockDefs ⟨[], [op'], Termin.hop ⟨[some a], m⟩⟩ = [] ++ [a] := defs_single hd'
  have hcase : ∀ k b, HoonMap.get gM.blocks k = some b →
      (k = p ∧ b = ⟨[], [op'], Termin.hop ⟨[some a], m⟩⟩) ∨
      (k = m ∧ b = ⟨[mm], [Pole.mov mm pro], Termin.hop (jmp0 out)⟩) ∨
      (k ≠ p ∧ k ≠ m ∧ HoonMap.get gB.blocks k = some b) := by
    intro k b hb
    rw [hblk] at hb
    by_cases h1 : k = p
    · rw [ite_eq_left h1] at hb
      exact Or.inl ⟨h1, (Option.some.inj hb).symm⟩
    · rw [ite_eq_right h1] at hb
      by_cases h2 : k = m
      · rw [ite_eq_left h2] at hb
        exact Or.inr (Or.inl ⟨h2, (Option.some.inj hb).symm⟩)
      · rw [ite_eq_right h2] at hb
        exact Or.inr (Or.inr ⟨h1, h2, hb⟩)
  have hdlt : ∀ k' d, d ∈ (pre k').filterMap aliasDst → d < gB.re := by
    intro k' d hd0
    obtain ⟨o2, ho2, hd2⟩ := List.mem_filterMap.1 hd0
    exact hpreR k' o2 ho2 d (aliasDst_regs hd2)
  have hGlt : ∀ k b, midView gB ent giv pre k = some b →
      (∀ r ∈ blockDefs b, r < gB.re) ∧ ∀ i r, ReadAt b i r → r < gB.re :=
    fun k b hb => midView_lt hMB hpreR hb
  refine ⟨?_, ?_, ?_, hrdU, ?_, ?_, hm0, ⟨?_, ?_⟩, ⟨?_, ?_⟩, hne, ?_, ?_, ?_⟩
  · have h1 := midView_at (o := ent) (giv := giv) (pre := pre) hp0 hpB
    rw [hprep] at h1
    exact h1
  · rw [aliasDst_ren, hd]
    show some (unproxy gB.cond pro) = some pro
    rw [hupro]
  · rw [aliasDst_ren, hd']
    show some (unproxy gB.cond a) = some a
    rw [ufix a ha]
  · rw [midView_ne0 hm0, hm]
    rfl
  · intro x b j hb hj
    by_cases hx : x = 0
    · rw [hx] at hb
      unfold midView at hb
      rw [ite_eq_left rfl] at hb
      cases hb
      have := hop_jmp hj
      rw [this]
      exact hentm
    · cases hbB : HoonMap.get gB.blocks x with
      | none =>
        rw [midView_ne0 hx, hbB] at hb
        cases hb
      | some bB =>
        obtain ⟨pa, ba, fa⟩ := bB
        rw [midView_at hx hbB] at hb
        cases hb
        have hj : j ∈ getJmps (renFin (unproxy gB.cond) fa) := hj
        rw [getJmps_ren] at hj
        obtain ⟨j0, hj0, rfl⟩ := List.mem_map.1 hj
        exact hclosed x _ j0 hbB hj0
  · rintro ⟨k, b, hb, hdd⟩
    have := (hGlt k b hb).1 a hdd
    omega
  · rintro ⟨k, b, i, hb, hdd⟩
    have := (hGlt k b hb).2 i a hdd
    omega
  · rintro ⟨k, b, hb, hdd⟩
    have := (hGlt k b hb).1 mm hdd
    omega
  · rintro ⟨k, b, i, hb, hdd⟩
    have := (hGlt k b hb).2 i mm hdd
    omega
  · have h1 := midView_at (o := ent) (giv := giv) (pre := pre) hp0
      (show HoonMap.get gM.blocks p = some ⟨[], [op'], Termin.hop ⟨[some a], m⟩⟩ by rw [hblk, ite_eq_left rfl])
    rw [hprep, hcond] at h1
    have e1 : renFin (unproxy gB.cond) (Termin.hop ⟨[some a], m⟩) = Termin.hop ⟨[some a], m⟩ := by
      show Termin.hop ⟨[some (unproxy gB.cond a)], m⟩ = _
      rw [ufix a ha]
    rw [e1] at h1
    exact h1
  · have h1 := midView_at (o := ent) (giv := giv) (pre := pre) hm0
      (show HoonMap.get gM.blocks m = some ⟨[mm], [Pole.mov mm pro], Termin.hop (jmp0 out)⟩ by
        rw [hblk, ite_eq_right hpm.symm, ite_eq_left rfl])
    rw [hprem, hcond] at h1
    have e1 : ([mm] : List Nat).map (unproxy gB.cond) = [mm] := by
      show [unproxy gB.cond mm] = _
      rw [ufix mm hmm]
    have e2 : [Pole.mov mm pro].map (renPole (unproxy gB.cond)) = [Pole.mov mm pro] := by
      show [Pole.mov (unproxy gB.cond mm) (unproxy gB.cond pro)] = _
      rw [ufix mm hmm, hupro]
    rw [e1, e2] at h1
    exact h1
  · intro x hxp hxm
    unfold midView
    by_cases hx : x = 0
    · rw [ite_eq_left hx, ite_eq_left hx]
    · rw [ite_eq_right hx, ite_eq_right hx, hblk, ite_eq_right hxp, ite_eq_right hxm, hcond]

set_option maxHeartbeats 3200000 in
/-- **`MidN` behind the merge block** (see the head of the file). -/
theorem merge_mid {gB gM : Comp.Gen TM} {ent : Nat} {giv : List Nat} {pre : Nat → List Pole}
    {p m out a mm pro : Nat} {op op' : Pole}
    (hMB : MidN gB ent giv pre)
    (hpB : HoonMap.get gB.blocks p = some ⟨[], [op], Termin.hop (jmp0 out)⟩)
    (hprep : pre p = []) (hprem : pre m = [])
    (hd : aliasDst op = some pro) (hd' : aliasDst op' = some a)
    (hrdU : ∀ r, r ∈ aliasReads (renPole (unproxy gB.cond) op') → r ∈ aliasReads (renPole (unproxy gB.cond) op))
    (hregs' : ∀ x ∈ poleRegs op', x = a ∨ x ∈ poleRegs op)
    (hm : HoonMap.get gB.blocks m = none) (hm0 : m ≠ 0) (hp0 : p ≠ 0)
    (hclosed : ∀ x b j, HoonMap.get gB.blocks x = some b → j ∈ getJmps b.fin → j.there ≠ m)
    (hentm : ent ≠ m)
    (ha : gB.re ≤ a) (hmm : gB.re ≤ mm) (hne : a ≠ mm) (hare : a < gM.re) (hmre : mm < gM.re)
    (hpreR : ∀ k, ∀ op ∈ pre k, ∀ x ∈ poleRegs op, x < gB.re)
    (hcond : gM.cond = gB.cond) (hre : gB.re ≤ gM.re) (hdrop : gM.drop = false)
    (hblk : ∀ k, HoonMap.get gM.blocks k =
      if k = p then some ⟨[], [op'], Termin.hop ⟨[some a], m⟩⟩
      else if k = m then some ⟨[mm], [Pole.mov mm pro], Termin.hop (jmp0 out)⟩
      else HoonMap.get gB.blocks k) :
    MidN gM ent giv pre := by
  have hcN : ∀ r, gB.re ≤ r → HoonMap.get gB.cond r = none := by
    intro r hr
    cases hcn : HoonMap.get gB.cond r with
    | none => rfl
    | some v =>
      have := (hMB.regs.2.2 r v hcn).1
      omega
  have ufix : ∀ r, gB.re ≤ r → unproxy gB.cond r = r := fun r hr => unproxy_fix (hcN r hr)
  have hproD : pro ∈ blockDefs ⟨[], [op], Termin.hop (jmp0 out)⟩ :=
    List.mem_append_right _ (List.mem_filterMap.2 ⟨op, List.mem_cons_self, hd⟩)
  have hproN : HoonMap.get gB.cond pro = none := hMB.proxy.1 p _ hpB pro hproD
  have hprolt : pro < gB.re := hMB.regs.1 p _ hpB pro (List.mem_append_right _ hproD)
  have hupro : unproxy gB.cond pro = pro := unproxy_fix hproN
  have hpm : p ≠ m := fun h => by
    rw [h, hm] at hpB
    cases hpB
  have hdM : blockDefs ⟨[mm], [Pole.mov mm pro], Termin.hop (jmp0 out)⟩ = [mm] ++ [pro] :=
    defs_single (show aliasDst (Pole.mov mm pro) = some pro from rfl)
  have hdP : blockDefs ⟨[], [op'], Termin.hop ⟨[some a], m⟩⟩ = [] ++ [a] := defs_single hd'
  have hcase : ∀ k b, HoonMap.get gM.blocks k = some b →
      (k = p ∧ b = ⟨[], [op'], Termin.hop ⟨[some a], m⟩⟩) ∨
      (k = m ∧ b = ⟨[mm], [Pole.mov mm pro], Termin.hop (jmp0 out)⟩) ∨
      (k ≠ p ∧ k ≠ m ∧ HoonMap.get gB.blocks k = some b) := by
    intro k b hb
    rw [hblk] at hb
    by_cases h1 : k = p
    · rw [ite_eq_left h1] at hb
      exact Or.inl ⟨h1, (Option.some.inj hb).symm⟩
    · rw [ite_eq_right h1] at hb
      by_cases h2 : k = m
      · rw [ite_eq_left h2] at hb
        exact Or.inr (Or.inl ⟨h2, (Option.some.inj hb).symm⟩)
      · rw [ite_eq_right h2] at hb
        exact Or.inr (Or.inr ⟨h1, h2, hb⟩)
  have hdlt : ∀ k' d, d ∈ (pre k').filterMap aliasDst → d < gB.re := by
    intro k' d hd0
    obtain ⟨o2, ho2, hd2⟩ := List.mem_filterMap.1 hd0
    exact hpreR k' o2 ho2 d (aliasDst_regs hd2)
  have hGlt : ∀ k b, midView gB ent giv pre k = some b →
      (∀ r ∈ blockDefs b, r < gB.re) ∧ ∀ i r, ReadAt b i r → r < gB.re :=
    fun k b hb => midView_lt hMB hpreR hb
  have MX := merge_ext hMB hpB hprep hprem hd hd' hrdU hm hm0 hp0 hclosed hentm ha hmm hne hpreR hcond hblk
  refine ⟨?_, ?_, ?_, ⟨?_, ?_⟩, ⟨hMB.given.1, ?_, ?_⟩, ?_, ⟨?_, ?_, ?_⟩, hdrop, ?_, hMB.gpre,
    gInv_merge MX hMB.view, ?_, ?_⟩
  · -- par
    intro k b hb
    rcases hcase k b hb with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, hb0⟩
    · exact List.nodup_nil
    · exact List.nodup_cons.2 ⟨List.not_mem_nil, List.nodup_nil⟩
    · exact hMB.par k b hb0
  · -- two
    intro k b j hb htw hj
    rcases hcase k b hb with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, hb0⟩
    · have htw : false = true := htw
      cases htw
    · have htw : false = true := htw
      cases htw
    · exact hMB.two k b j hb0 htw hj
  · -- arity
    intro k b j b2 hb hj hb2
    rcases hcase k b hb with ⟨hk, rfl⟩ | ⟨hk, rfl⟩ | ⟨hkp, hkm, hb0⟩
    · have := hop_jmp hj
      subst this
      have hb2 : HoonMap.get gM.blocks m = some b2 := hb2
      rw [hblk, ite_eq_right hpm.symm, ite_eq_left rfl] at hb2
      cases hb2
      rfl
    · have := hop_jmp hj
      subst this
      have hb2 : HoonMap.get gM.blocks out = some b2 := hb2
      rcases hcase out b2 hb2 with ⟨_, rfl⟩ | ⟨hom, _⟩ | ⟨_, _, hb20⟩
      · rfl
      · exact absurd hom (hclosed p _ (jmp0 out) hpB (hop_mem_jmps _))
      · exact hMB.arity p _ (jmp0 out) b2 hpB (hop_mem_jmps _) hb20
    · have hjm := hclosed k b j hb0 hj
      rcases hcase j.there b2 hb2 with ⟨hjp, rfl⟩ | ⟨hjm', _⟩ | ⟨_, _, hb20⟩
      · have := hMB.arity k b j _ hb0 hj (by rw [hjp]; exact hpB)
        exact this
      · exact absurd hjm' hjm
      · exact hMB.arity k b j b2 hb0 hj hb20
  · -- proxy, the definitions
    intro k b hb r hr
    rw [hcond]
    rcases hcase k b hb with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, hb0⟩
    · rw [hdP] at hr
      have hr' : r = a := by simpa using hr
      rw [hr']
      exact hcN a ha
    · rw [hdM] at hr
      have hr' : r = mm ∨ r = pro := by simpa using hr
      rcases hr' with c | c
      · rw [c]
        exact hcN mm hmm
      · rw [c]
        exact hproN
    · exact hMB.proxy.1 k b hb0 r hr
  · -- proxy, the bases
    intro k e' hk
    rw [hcond] at hk ⊢
    exact hMB.proxy.2 k e' hk
  · -- given, below `re-gen`
    intro r hr
    have := hMB.given.2.1 r hr
    exact ⟨by rw [hcond]; exact this.1, by omega⟩
  · -- given, no block defines one
    intro r hr k b hb hdd
    have hlt := (hMB.given.2.1 r hr).2
    rcases hcase k b hb with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, hb0⟩
    · rw [hdP] at hdd
      have hr' : r = a := by simpa using hdd
      omega
    · rw [hdM] at hdd
      have hr' : r = mm ∨ r = pro := by simpa using hdd
      rcases hr' with c | c
      · omega
      · exact hMB.given.2.2 r hr p _ hpB (by rw [c]; exact hproD)
    · exact hMB.given.2.2 r hr k b hb0 hdd
  · -- ent
    obtain ⟨b, hb, hp⟩ := hMB.ent
    by_cases hk : ent = p
    · exact ⟨_, by rw [hblk, ite_eq_left hk], rfl⟩
    · exact ⟨b, by rw [hblk, ite_eq_right hk, ite_eq_right hentm]; exact hb, hp⟩
  · -- regs, the definitions
    intro k b hb x hx
    rcases hcase k b hb with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, hb0⟩
    · have hx : x ∈ ([] : List Nat) ++ blockDefs ⟨[], [op'], Termin.hop ⟨[some a], m⟩⟩ := hx
      rw [hdP] at hx
      have hx' : x = a := by simpa using hx
      omega
    · have hx : x ∈ [mm] ++ blockDefs ⟨[mm], [Pole.mov mm pro], Termin.hop (jmp0 out)⟩ := hx
      rw [hdM] at hx
      have hx' : x = mm ∨ x = mm ∨ x = pro := by simpa using hx
      omega
    · have := hMB.regs.1 k b hb0 x hx
      omega
  · -- regs, the registers named
    intro k b hb x hx
    rcases hcase k b hb with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, hb0⟩
    · have hx : x ∈ [op'].flatMap poleRegs ++ finRegs (Termin.hop ⟨[some a], m⟩) := hx
      rcases List.mem_append.1 hx with c | c
      · have c : x ∈ poleRegs op' := by simpa using c
        rcases hregs' x c with c' | c'
        · omega
        · have := hMB.regs.2.1 p _ hpB x (List.mem_append_left _ (by simpa using c'))
          omega
      · have hx' : x = a := by simpa [finRegs, jmpRegs] using c
        omega
    · have hx : x ∈ [Pole.mov mm pro].flatMap poleRegs ++ finRegs (Termin.hop (jmp0 out)) := hx
      have hx' : x = mm ∨ x = pro := by simpa [poleRegs, finRegs, jmpRegs, jmp0] using hx
      omega
    · have := hMB.regs.2.1 k b hb0 x hx
      omega
  · -- regs, the proxies
    intro k e' hk
    rw [hcond] at hk
    have := hMB.regs.2.2 k e' hk
    exact ⟨by omega, by omega⟩
  · -- args
    intro k b j r hb hj hr k'
    rw [hcond]
    rcases hcase k b hb with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, hb0⟩
    · have := hop_jmp hj
      subst this
      have hr : some r ∈ [some a] := hr
      have hra : r = a := Option.some.inj (List.mem_singleton.1 hr)
      rw [hra, ufix a ha]
      intro hmem
      have := hdlt k' a hmem
      omega
    · have := hop_jmp hj
      subst this
      exact absurd hr List.not_mem_nil
    · exact hMB.args k b j r hb0 hj hr k'
  · -- psrc
    intro k op1 r z bz hop hr hf hz
    rw [hcond] at hr
    have hkm : k ≠ m := fun h => by
      rw [h, hprem] at hop
      cases hop
    have hrlt : r < gB.re := by
      obtain ⟨x, hx, rfl⟩ := reads_ren _ hr
      exact unproxy_lt hMB.regs.2.2 (hpreR k op1 hop x (reads_sub hx))
    rcases MX.blk hz with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨hzp, hzm, hz0⟩
    · exact List.not_mem_nil
    · intro hpar
      have hpar : r ∈ [mm] := hpar
      have := List.mem_singleton.1 hpar
      omega
    · exact hMB.psrc k op1 r z bz hop hr ((MX.reach hf hzm).1 hkm) hz0
  · -- rsrc
    intro k k' op1 r hop hr
    rw [hcond]
    exact hMB.rsrc k k' op1 r hop hr

end Formalization.SkaModel.Total
