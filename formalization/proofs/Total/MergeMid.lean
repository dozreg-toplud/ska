import proofs.Total.GMerge
import proofs.Total.FreeMid
import proofs.Total.SoftStepNoTry

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# `MidN` behind the merge block of a call

`merge_mid`: a state `gM` that is the state `gB` with the block `p = [] ops hop out` (the call and its `%rtl`, into the
registers `pro`) rewritten to `[] ops' hop opt m` and a new block `m = mer movs hop out`, the registers `opt` and `mer` new, has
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
    {p m out : Nat} {opt mer pro : List Nat} {ops ops' movs : List Pole}
    (hMB : MidN gB ent giv pre)
    (hpB : HoonMap.get gB.blocks p = some ⟨[], ops, Termin.hop (jmp0 out)⟩)
    (hprep : pre p = []) (hprem : pre m = [])
    (hd : ops.filterMap aliasDst = pro) (hd' : ops'.filterMap aliasDst = opt) (hdm : movs.filterMap aliasDst = pro)
    (hno : opt.Nodup) (hnm : mer.Nodup)
    (hrdU : ∀ (i : Nat) (op : Pole) (r : Nat), ops'[i]? = some op → r ∈ aliasReads (renPole (unproxy gB.cond) op) →
      ∃ op0, ops[0]? = some op0 ∧ r ∈ aliasReads (renPole (unproxy gB.cond) op0))
    (hrm : ∀ op ∈ movs, ∀ r ∈ aliasReads op, r ∈ mer) (hmR : ∀ op ∈ movs, ∀ x ∈ poleRegs op, x ∈ mer ∨ x ∈ pro)
    (hm : HoonMap.get gB.blocks m = none) (hm0 : m ≠ 0) (hp0 : p ≠ 0)
    (hclosed : ∀ x b j, HoonMap.get gB.blocks x = some b → j ∈ getJmps b.fin → j.there ≠ m)
    (hentm : ent ≠ m)
    (ha : ∀ a ∈ opt, gB.re ≤ a) (hmm : ∀ a ∈ mer, gB.re ≤ a) (hne : ∀ a ∈ opt, a ∉ mer)
    (hpreR : ∀ k, ∀ op ∈ pre k, ∀ x ∈ poleRegs op, x < gB.re)
    (hcond : gM.cond = gB.cond)
    (hblk : ∀ k, HoonMap.get gM.blocks k =
      if k = p then some ⟨[], ops', Termin.hop ⟨opt.map some, m⟩⟩
      else if k = m then some ⟨mer, movs, Termin.hop (jmp0 out)⟩
      else HoonMap.get gB.blocks k) :
    MergeExt (midView gB ent giv pre) (midView gM ent giv pre) 0 p m out opt mer pro
      (ops.map (renPole (unproxy gB.cond))) (ops'.map (renPole (unproxy gB.cond))) movs := by
  have hcN : ∀ r, gB.re ≤ r → HoonMap.get gB.cond r = none := by
    intro r hr
    cases hcn : HoonMap.get gB.cond r with
    | none => rfl
    | some v =>
      have := (hMB.regs.2.2 r v hcn).1
      omega
  have ufix : ∀ r, gB.re ≤ r → unproxy gB.cond r = r := fun r hr => unproxy_fix (hcN r hr)
  have hproD : ∀ r ∈ pro, r ∈ blockDefs ⟨[], ops, Termin.hop (jmp0 out)⟩ := fun r hr =>
    List.mem_append_right _ (by rw [hd]; exact hr)
  have hproN : ∀ r ∈ pro, HoonMap.get gB.cond r = none := fun r hr => hMB.proxy.1 p _ hpB r (hproD r hr)
  have hprolt : ∀ r ∈ pro, r < gB.re := fun r hr => hMB.regs.1 p _ hpB r (List.mem_append_right _ (hproD r hr))
  have hupro : ∀ r ∈ pro, unproxy gB.cond r = r := fun r hr => unproxy_fix (hproN r hr)
  have hpm : p ≠ m := fun h => by
    rw [h, hm] at hpB
    cases hpB
  have hdM : blockDefs ⟨mer, movs, Termin.hop (jmp0 out)⟩ = mer ++ pro := congrArg (mer ++ ·) hdm
  have hdP : blockDefs ⟨[], ops', Termin.hop ⟨opt.map some, m⟩⟩ = opt := hd'
  have hcase : ∀ k b, HoonMap.get gM.blocks k = some b →
      (k = p ∧ b = ⟨[], ops', Termin.hop ⟨opt.map some, m⟩⟩) ∨
      (k = m ∧ b = ⟨mer, movs, Termin.hop (jmp0 out)⟩) ∨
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
  have homap : opt.map (unproxy gB.cond) = opt := map_fix fun r hr => ufix r (ha r hr)
  have hmmap : mer.map (unproxy gB.cond) = mer := map_fix fun r hr => ufix r (hmm r hr)
  have hvmap : movs.map (renPole (unproxy gB.cond)) = movs := by
    refine (List.map_congr_left (fun op hop => renPole_id _ op fun x hx => ?_)).trans (List.map_id _)
    rcases hmR op hop x hx with c | c
    · exact ufix x (hmm x c)
    · exact hupro x c
  refine ⟨?_, ?_, ?_, hdm, ?_, hrm, hno, hnm, ?_, ?_, hm0, fun a hao => ⟨?_, ?_⟩, fun mm hmo => ⟨?_, ?_⟩, hne, ?_, ?_, ?_⟩
  · have h1 := midView_at (o := ent) (giv := giv) (pre := pre) hp0 hpB
    rw [hprep] at h1
    simp only [List.map_nil, List.append_nil] at h1
    exact h1
  · rw [defs_ren, hd]
    exact map_fix hupro
  · rw [defs_ren, hd']
    exact homap
  · intro i op r hop hr
    rw [List.getElem?_map] at hop
    obtain ⟨op1, hop1, rfl⟩ := Option.map_eq_some_iff.1 hop
    obtain ⟨op0, h0, h1⟩ := hrdU i op1 r hop1 hr
    exact ⟨_, by rw [List.getElem?_map, h0]; rfl, h1⟩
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
    have := ha a hao
    omega
  · rintro ⟨k, b, i, hb, hdd⟩
    have := (hGlt k b hb).2 i a hdd
    have := ha a hao
    omega
  · rintro ⟨k, b, hb, hdd⟩
    have := (hGlt k b hb).1 mm hdd
    have := hmm mm hmo
    omega
  · rintro ⟨k, b, i, hb, hdd⟩
    have := (hGlt k b hb).2 i mm hdd
    have := hmm mm hmo
    omega
  · have h1 := midView_at (o := ent) (giv := giv) (pre := pre) hp0
      (show HoonMap.get gM.blocks p = some ⟨[], ops', Termin.hop ⟨opt.map some, m⟩⟩ by rw [hblk, ite_eq_left rfl])
    rw [hprep, hcond] at h1
    have e1 : renFin (unproxy gB.cond) (Termin.hop ⟨opt.map some, m⟩) = Termin.hop ⟨opt.map some, m⟩ := by
      show Termin.hop ⟨(opt.map some).map (Option.map (unproxy gB.cond)), m⟩ = _
      have e0 : (opt.map some).map (Option.map (unproxy gB.cond)) = (opt.map (unproxy gB.cond)).map some := by
        rw [List.map_map, List.map_map]
        rfl
      rw [e0, homap]
    rw [e1] at h1
    simp only [List.map_nil, List.append_nil] at h1
    exact h1
  · have h1 := midView_at (o := ent) (giv := giv) (pre := pre) hm0
      (show HoonMap.get gM.blocks m = some ⟨mer, movs, Termin.hop (jmp0 out)⟩ by
        rw [hblk, ite_eq_right hpm.symm, ite_eq_left rfl])
    rw [hprem, hcond] at h1
    rw [hmmap, hvmap] at h1
    simp only [List.map_nil, List.append_nil] at h1
    exact h1
  · intro x hxp hxm
    unfold midView
    by_cases hx : x = 0
    · rw [ite_eq_left hx, ite_eq_left hx]
    · rw [ite_eq_right hx, ite_eq_right hx, hblk, ite_eq_right hxp, ite_eq_right hxm, hcond]

set_option maxHeartbeats 3200000 in
/-- **`MidN` behind the merge block** (see the head of the file). -/
theorem merge_mid {gB gM : Comp.Gen TM} {ent : Nat} {giv : List Nat} {pre : Nat → List Pole}
    {p m out : Nat} {opt mer pro : List Nat} {ops ops' movs : List Pole}
    (hMB : MidN gB ent giv pre)
    (hpB : HoonMap.get gB.blocks p = some ⟨[], ops, Termin.hop (jmp0 out)⟩)
    (hprep : pre p = []) (hprem : pre m = [])
    (hd : ops.filterMap aliasDst = pro) (hd' : ops'.filterMap aliasDst = opt) (hdm : movs.filterMap aliasDst = pro)
    (hno : opt.Nodup) (hnm : mer.Nodup) (hlen : opt.length = mer.length)
    (hrdU : ∀ (i : Nat) (op : Pole) (r : Nat), ops'[i]? = some op → r ∈ aliasReads (renPole (unproxy gB.cond) op) →
      ∃ op0, ops[0]? = some op0 ∧ r ∈ aliasReads (renPole (unproxy gB.cond) op0))
    (hrm : ∀ op ∈ movs, ∀ r ∈ aliasReads op, r ∈ mer) (hmR : ∀ op ∈ movs, ∀ x ∈ poleRegs op, x ∈ mer ∨ x ∈ pro)
    (hregs' : ∀ op ∈ ops', ∀ x ∈ poleRegs op, x ∈ opt ∨ ∃ op0 ∈ ops, x ∈ poleRegs op0)
    (hm : HoonMap.get gB.blocks m = none) (hm0 : m ≠ 0) (hp0 : p ≠ 0)
    (hclosed : ∀ x b j, HoonMap.get gB.blocks x = some b → j ∈ getJmps b.fin → j.there ≠ m)
    (hentm : ent ≠ m)
    (ha : ∀ a ∈ opt, gB.re ≤ a) (hmm : ∀ a ∈ mer, gB.re ≤ a) (hne : ∀ a ∈ opt, a ∉ mer)
    (hare : ∀ a ∈ opt, a < gM.re) (hmre : ∀ a ∈ mer, a < gM.re)
    (hpreR : ∀ k, ∀ op ∈ pre k, ∀ x ∈ poleRegs op, x < gB.re)
    (hcond : gM.cond = gB.cond) (hre : gB.re ≤ gM.re) (hdrop : gM.drop = false)
    (hblk : ∀ k, HoonMap.get gM.blocks k =
      if k = p then some ⟨[], ops', Termin.hop ⟨opt.map some, m⟩⟩
      else if k = m then some ⟨mer, movs, Termin.hop (jmp0 out)⟩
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
  have hproD : ∀ r ∈ pro, r ∈ blockDefs ⟨[], ops, Termin.hop (jmp0 out)⟩ := fun r hr =>
    List.mem_append_right _ (by rw [hd]; exact hr)
  have hproN : ∀ r ∈ pro, HoonMap.get gB.cond r = none := fun r hr => hMB.proxy.1 p _ hpB r (hproD r hr)
  have hprolt : ∀ r ∈ pro, r < gB.re := fun r hr => hMB.regs.1 p _ hpB r (List.mem_append_right _ (hproD r hr))
  have hupro : ∀ r ∈ pro, unproxy gB.cond r = r := fun r hr => unproxy_fix (hproN r hr)
  have hpm : p ≠ m := fun h => by
    rw [h, hm] at hpB
    cases hpB
  have hdM : blockDefs ⟨mer, movs, Termin.hop (jmp0 out)⟩ = mer ++ pro := congrArg (mer ++ ·) hdm
  have hdP : blockDefs ⟨[], ops', Termin.hop ⟨opt.map some, m⟩⟩ = opt := hd'
  have hcase : ∀ k b, HoonMap.get gM.blocks k = some b →
      (k = p ∧ b = ⟨[], ops', Termin.hop ⟨opt.map some, m⟩⟩) ∨
      (k = m ∧ b = ⟨mer, movs, Termin.hop (jmp0 out)⟩) ∨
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
  have MX := merge_ext hMB hpB hprep hprem hd hd' hdm hno hnm hrdU hrm hmR hm hm0 hp0 hclosed hentm ha hmm hne hpreR hcond hblk
  refine ⟨?_, ?_, ?_, ⟨?_, ?_⟩, ⟨hMB.given.1, ?_, ?_⟩, ?_, ⟨?_, ?_, ?_⟩, hdrop, ?_, hMB.gpre,
    gInv_merge MX hMB.view, ?_, ?_⟩
  · -- par
    intro k b hb
    rcases hcase k b hb with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, hb0⟩
    · exact List.nodup_nil
    · exact hnm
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
      show (opt.map some).length = mer.length
      rw [List.length_map]
      exact hlen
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
      exact hcN r (ha r hr)
    · rw [hdM] at hr
      rcases List.mem_append.1 hr with c | c
      · exact hcN r (hmm r c)
      · exact hproN r c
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
      have := ha r hdd
      omega
    · rw [hdM] at hdd
      rcases List.mem_append.1 hdd with c | c
      · have := hmm r c
        omega
      · exact hMB.given.2.2 r hr p _ hpB (hproD r c)
    · exact hMB.given.2.2 r hr k b hb0 hdd
  · -- ent
    obtain ⟨b, hb, hp⟩ := hMB.ent
    by_cases hk : ent = p
    · exact ⟨_, by rw [hblk, ite_eq_left hk], rfl⟩
    · exact ⟨b, by rw [hblk, ite_eq_right hk, ite_eq_right hentm]; exact hb, hp⟩
  · -- regs, the definitions
    intro k b hb x hx
    rcases hcase k b hb with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, hb0⟩
    · have hx : x ∈ ([] : List Nat) ++ blockDefs ⟨[], ops', Termin.hop ⟨opt.map some, m⟩⟩ := hx
      rw [hdP] at hx
      exact hare x (by simpa using hx)
    · have hx : x ∈ mer ++ blockDefs ⟨mer, movs, Termin.hop (jmp0 out)⟩ := hx
      rw [hdM] at hx
      have hx' : x ∈ mer ∨ x ∈ pro := by
        simp only [List.mem_append] at hx
        rcases hx with c | c | c
        · exact Or.inl c
        · exact Or.inl c
        · exact Or.inr c
      rcases hx' with c | c
      · exact hmre x c
      · have := hprolt x c
        omega
    · have := hMB.regs.1 k b hb0 x hx
      omega
  · -- regs, the registers named
    intro k b hb x hx
    rcases hcase k b hb with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, hb0⟩
    · have hx : x ∈ ops'.flatMap poleRegs ++ finRegs (Termin.hop ⟨opt.map some, m⟩) := hx
      rcases List.mem_append.1 hx with c | c
      · obtain ⟨op, hop, c⟩ := List.mem_flatMap.1 c
        rcases hregs' op hop x c with c' | ⟨op0, hop0, c'⟩
        · exact hare x c'
        · have := hMB.regs.2.1 p _ hpB x (List.mem_append_left _ (List.mem_flatMap.2 ⟨op0, hop0, c'⟩))
          omega
      · exact hare x (by simpa [finRegs, jmpRegs] using c)
    · have hx : x ∈ movs.flatMap poleRegs ++ finRegs (Termin.hop (jmp0 out)) := hx
      have hx' : x ∈ mer ∨ x ∈ pro := by
        rcases List.mem_append.1 hx with c | c
        · obtain ⟨op, hop, c⟩ := List.mem_flatMap.1 c
          exact hmR op hop x c
        · simp [finRegs, jmpRegs, jmp0] at c
      rcases hx' with c | c
      · exact hmre x c
      · have := hprolt x c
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
      have hra : r ∈ opt := by simpa using hr
      have hge := ha r hra
      rw [ufix r hge]
      intro hmem
      have := hdlt k' r hmem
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
      have := hmm r hpar
      omega
    · exact hMB.psrc k op1 r z bz hop hr ((MX.reach hf hzm).1 hkm) hz0
  · -- rsrc
    intro k k' op1 r hop hr
    rw [hcond]
    exact hMB.rsrc k k' op1 r hop hr

end Formalization.SkaModel.Total
