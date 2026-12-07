import lemmas.Ska.DefFirstRunSoft
import lemmas.Ska.DownParVPes
import lemmas.Ska.RawInvCLIJ
import lemmas.Ska.RunTotalFin
import lemmas.Ska.RunTotalDone
import lemmas.Ska.RawInvCLKUKey
import lemmas.Compiler.CompSccLoopSoftFinGate
import lemmas.Ska.BakeNeed
import lemmas.Compiler.CompRunGoalL

/-!
# `+coerce-soft` keeps "no defined register live" (track O49h)

`DFStages.pes` asked that `+coerce-soft`, at a pessimized need, leaves no defined register live at
the first try (`DFPes`).  **`dfPes_of`** proves it from the facts of the state where it starts
(`PesStart`, EXECUTED, `checks/Ska/DefFirstRunSoftCheck.lean` [26]) and `NoDefLive` at the entry,
so the field now asks `PesStart`.  The route (track O49f / O49g): the walk's registers are fresh
(`coerceSoftW_req`, `coerceSoftW_nd`); the fail block reads only the walk need's registers
(`softConsM_ops`, `opsRF_or_defsOf`) and has no successor; the tries (`tryFold_live`) leave live a
tried register, what is live at the fail block, or what is live at the entry and of no tried need;
the entry's blocks are kept (`live_frame_in`).  The try and fail blocks mention only registers
`unproxy` fixes, so they are the same modulo `unproxy`.
-/

set_option linter.unusedSectionVars false

namespace Formalization
namespace SkaModel
namespace Raw

open Nock Opt Comp Lazy

variable {Map : Type → Type} [HoonMap Map]

/-- **Live in a frame closed under jumps** (track O49h): if `bl'` keeps the blocks of `bl` below `L`
and every jump of a block of `bl` below `L` stays below `L`, a register live in `bl'` at a label below
`L` is live in `bl` there (`live_frame_to` is the case of jumps going down). -/
theorem live_frame_in {bl bl' : Map Blob} {L : Nat}
    (hc : ∀ x b, x < L → HoonMap.get bl x = some b → ∀ j ∈ getJmps b.fin, j.there < L)
    (he : ∀ x, x < L → HoonMap.get bl' x = HoonMap.get bl x) {k r : Nat} (h : Live bl' k r) (hk : k < L) :
    Live bl k r := by
  induction h with
  | @here k b r hb hr => rw [he k hk] at hb; exact Live.here hb hr
  | @next k b j r hb hj _ hd' ih =>
    rw [he k hk] at hb
    exact Live.next hb hj (ih (hc k b hk hb j hj)) hd'

theorem finIn_jumpOpR {P : Nat → Prop} (b : Bell) (rin : Option Noun) {rub : Nat} (h : P rub) :
    FinIn P (jumpOpR b rin (some rub) []) := by
  cases rin <;> exact h

theorem finRegs_jumpOpR (b : Bell) (rin : Option Noun) {rub y : Nat}
    (h : y ∈ finRegs (jumpOpR b rin (some rub) [])) : y = rub := by
  cases rin <;> simpa [jumpOpR, finRegs] using h

section Pes

variable [HoonMapKeys Map] [MapKeys Map]

/-- **`+coerce-soft` keeps `NoDefLive`** (track O49h): from the facts where it starts (`PesStart`)
and no defined register live at the entry, no defined register is live at the first try. -/
theorem dfPes_of (ring : Bell → Option Noun) (pes : Option (Bell × NeedOrd)) {ned : Need} {e : Nat}
    {g : Comp.Gen Map} (P : PesStart ned e g) (N : NoDefLive (unpM g) e) : DFPes ring pes ned e g := by
  rcases pes with _ | ⟨b, np⟩
  · trivial
  intro nd first g' h
  unfold coerceSoftM at h
  rw [bind_apply] at h
  cases e1 : (coerceSoftW np ned [] : CM Map (Need × List (Nat × Need))) g with
  | none => rw [e1] at h; cases h
  | some x1 =>
  obtain ⟨⟨nd0, req⟩, gw⟩ := x1
  obtain ⟨⟨kw, egw, hkw⟩, new, ereq, hnew⟩ := coerceSoftW_req np ned [] g _ gw e1
  obtain ⟨Wq, Wn⟩ := coerceSoftW_nd np ned [] g _ gw P.dist e1
  simp only [List.append_nil] at ereq
  have cw : gw.cond = g.cond := by rw [egw]
  have bw : gw.blocks = g.blocks := by rw [egw]
  have bow : gw.bo = g.bo := by rw [egw]
  have hreq : ∀ a ∈ req, g.re ≤ a.1 ∧ a.1 < gw.re ∧ ∀ y, NMem a.2 y → NMem ned y := by
    intro a ha
    have ha' : a ∈ new := by rw [← ereq]; exact ha
    obtain ⟨l1, l2⟩ := hnew a ha'
    exact ⟨l1, (Wq a ha).resolve_left List.not_mem_nil, l2⟩
  have grw : g.re ≤ gw.re := by rw [egw]; exact hkw
  rw [e1] at h
  simp only [Option.bind_some] at h
  rw [bind_apply] at h
  simp only [get, getThe, MonadStateOf.get, StateT.get, Option.pure_def, Option.bind_some] at h
  by_cases hc : req = [] ∨ gw.drop = true
  · rw [if_pos hc] at h
    have h' : ((nd0, e), gw) = ((nd, first), g') := Option.some.inj h
    simp only [Prod.mk.injEq] at h'
    obtain ⟨⟨-, h1⟩, h2⟩ := h'
    rw [← h1, ← h2]
    have unpw : unpM gw = unpM g := by unfold unpM; rw [cw, bw]
    rw [unpw]; exact N
  rw [if_neg hc, bind_apply] at h
  have hdw : gw.drop = false := by
    cases hd : gw.drop
    · rfl
    · exact absurd (Or.inr hd) hc
  cases e2 : (softConsM [] nd0 1 b.less : CM Map (List Pole × Nat)) gw with
  | none => rw [e2] at h; cases h
  | some x2 =>
  obtain ⟨⟨kon, rub⟩, gc⟩ := x2
  obtain ⟨egc, hrc, Kr, Kd, Kb⟩ := softConsM_ops [] nd0 1 b.less gw gc kon rub e2
  rw [e2] at h
  simp only [Option.bind_some] at h
  rw [bind_apply] at h
  cases e3 : (emit ⟨[], kon, jumpOpR b (ring b) (some rub) []⟩ : CM Map Nat) gc with
  | none => rw [e3] at h; cases h
  | some x3 =>
  obtain ⟨fail, ge⟩ := x3
  have hdc : gc.drop = false := by rw [egc]; exact hdw
  obtain ⟨efail, ebo, edr, ebl, eco⟩ := emit_put hdc e3
  obtain ⟨blkF, eF⟩ : ∃ x : Blob, x = ⟨[], kon, jumpOpR b (ring b) (some rub) []⟩ := ⟨_, rfl⟩
  rw [← eF] at ebl
  have ere := emit_re hdc e3
  rw [e3] at h
  simp only [Option.bind_some] at h
  rw [bind_apply] at h
  cases e4 : (req.foldlM (fun nxt (x : Nat × Need) => monoTryCall x.2 nxt x.1 fail) e : CM Map Nat) ge with
  | none => rw [e4] at h; cases h
  | some x4 =>
  obtain ⟨first0, g4⟩ := x4
  rw [e4] at h
  have h' : ((nd0, first0), g4) = ((nd, first), g') := Option.some.inj h
  simp only [Prod.mk.injEq] at h'
  obtain ⟨⟨-, h1⟩, h2⟩ := h'
  rw [← h1, ← h2]
  have cc : gc.cond = g.cond := by rw [egc]; exact cw
  have bc : gc.blocks = g.blocks := by rw [egc]; exact bw
  have boc : gc.bo = g.bo := by rw [egc]; exact bow
  obtain ⟨Fc, F1, -, -, ⟨Fre, FN⟩, FL⟩ :=
    tryFold_live Prod.fst Prod.snd fail req e ge g4 first0 (by rw [edr]; exact hdc) e4
  have c4 : g4.cond = g.cond := by rw [Fc, eco, cc]
  -- the registers `unproxy` fixes
  have U : ∀ y, (NMem ned y ∨ g.re ≤ y) → unproxy g4.cond y = y := by
    intro y hy; rw [c4]
    rcases hy with hy | hy
    · exact P.nedUnp y hy
    · exact P.unpRe y hy
  -- the fail block
  have hnd : ∀ y, NMem nd0 y → NMem ned y ∨ g.re ≤ y := by
    intro y hy
    rcases Wn y hy with ⟨h1, -⟩ | ⟨h1, -⟩
    · exact Or.inl h1
    · exact Or.inr h1
  have hrub : NMem nd0 rub ∨ rub ∈ defsOf kon := by
    rcases Kb with k | k | k
    · simp at k
    · exact Or.inl (nmem_of_nroot k)
    · exact Or.inr k
  have renF : renBlob (unproxy g4.cond) blkF = blkF := by
    have hP : BlobIn (fun y => NMem ned y ∨ g.re ≤ y) blkF := by
      rw [eF]
      refine And.intro (fun x hx => absurd hx List.not_mem_nil) (And.intro ?_ ?_)
      · intro p hp x hx
        rcases opsRF_or_defsOf kon hp hx with r | d
        · rcases Kr x r with r | ⟨q, hq, -⟩
          · exact hnd x r
          · exact absurd hq List.not_mem_nil
        · exact Or.inr (by have := (Kd x d).1; omega)
      · refine finIn_jumpOpR b (ring b) ?_
        rcases hrub with r | d
        · exact hnd rub r
        · exact Or.inr (by have := (Kd rub d).1; omega)
    rw [renBlob_congr (v := id) (fun x hx => U x hx) hP, renBlob_id]
  -- the try blocks
  have renT : ∀ k b0, ge.bo ≤ k → k < g4.bo → HoonMap.get g4.blocks k = some b0 →
      renBlob (unproxy g4.cond) b0 = b0 := by
    intro k b0 k1 k2 hb
    have hB := (FN k b0 k1 k2 hb).1
    have hU : ∀ x, ((∃ a ∈ req, x = a.1 ∨ NMem a.2 x) ∨ ge.re ≤ x) → unproxy g4.cond x = id x := by
      intro x hx
      apply U
      rcases hx with ⟨a, ha, rfl | hn⟩ | hx
      · exact Or.inr (hreq a ha).1
      · exact Or.inl ((hreq a ha).2.2 x hn)
      · right; omega
    rw [renBlob_congr hU hB, renBlob_id]
  have getU : ∀ k, HoonMap.get (unpM g4) k = (HoonMap.get g4.blocks k).map (renBlob (unproxy g4.cond)) :=
    fun k => by unfold unpM; rw [get_mapVals]
  have getUg : ∀ k, HoonMap.get (unpM g) k = (HoonMap.get g.blocks k).map (renBlob (unproxy g.cond)) :=
    fun k => by unfold unpM; rw [get_mapVals]
  -- the old blocks
  have old : ∀ k, k < ge.bo ∨ g4.bo ≤ k → k ≠ gc.bo → HoonMap.get (unpM g4) k = HoonMap.get (unpM g) k := by
    intro k hk hne
    rw [getU, getUg, F1 k hk, ebl, HoonMap.get_put, if_neg hne, bc, c4]
  -- what the try blocks and the fail block define
  have hND : ∀ y, y < gw.re → ¬ Defd (unpM g) y → (∀ a ∈ req, ¬ NMem a.2 y) → ¬ Defd (unpM g4) y := by
    intro y hy hu hn hD
    obtain ⟨k, bk, hk, hd⟩ := defd_iff.mp hD
    by_cases c1 : ge.bo ≤ k ∧ k < g4.bo
    · rw [getU] at hk
      obtain ⟨b0, hb0, rfl⟩ := Option.map_eq_some_iff.mp hk
      rw [renT k b0 c1.1 c1.2 hb0] at hd
      rcases (FN k b0 c1.1 c1.2 hb0).2 y hd with ⟨a, ha, hm⟩ | hm
      · exact hn a ha hm
      · omega
    · have c1' : k < ge.bo ∨ g4.bo ≤ k := by
        rcases Nat.lt_or_ge k ge.bo with h | h
        · exact Or.inl h
        · exact Or.inr (Nat.le_of_not_lt fun h' => c1 ⟨h, h'⟩)
      by_cases c2 : k = gc.bo
      · subst c2
        rw [getU, F1 gc.bo (Or.inl (by omega)), ebl, HoonMap.get_put, if_pos rfl] at hk
        simp only [Option.map_some, Option.some.injEq] at hk
        rw [← hk, renF, eF] at hd
        simp only [blockDefs, List.nil_append] at hd
        have := (Kd y (mem_defsOf.mpr (List.mem_filterMap.mp hd))).1
        omega
      · rw [old k c1' c2] at hk
        exact hu (defd_iff.mpr ⟨k, bk, hk, hd⟩)
  -- liveness
  intro y hy
  have hbl : ∀ k, ge.bo ≤ k → k < g4.bo → HoonMap.get (unpM g4) k = HoonMap.get g4.blocks k := by
    intro k k1 k2
    rw [getU]
    cases hb : HoonMap.get g4.blocks k with
    | none => rfl
    | some b0 => simp only [Option.map_some]; rw [renT k b0 k1 k2 hb]
  have fresh : ∀ y, g.re ≤ y → y < gw.re → ¬ Defd (unpM g4) y := fun y h1 h2 =>
    hND y h2 (fun hd => by have := P.defLt y hd; omega)
      (fun a _ hm => by have := P.nedLt y ((hreq a ‹_›).2.2 y hm); omega)
  rcases FL id (unpM g4) (Live (unpM g4)) (liveInv_live _) (fun _ _ => rfl)
    (fun k k1 k2 => by rw [hbl k k1 k2]; cases HoonMap.get g4.blocks k <;> simp [renBlob_id]) y hy with ⟨a, ha, rfl⟩ | hf | ⟨ho, hn⟩
  · exact fresh _ (hreq a ha).1 (hreq a ha).2.1
  · -- the fail block: no successor, reads registers of the walk's need
    have hF : HoonMap.get (unpM g4) fail = some blkF := by
      rw [getU, F1 fail (Or.inl (by omega)), ebl, HoonMap.get_put, if_pos efail]
      simp only [Option.map_some]; rw [renF]
    rcases live_iff.mp hf with ⟨b', hb', hr | ⟨j, hj, -, -⟩⟩ <;> rw [hF] at hb' <;> cases hb'
    · rw [eF] at hr
      have hm : NMem nd0 y := by
        rcases hr.2 with r | ⟨nd', r⟩
        · rcases Kr y r with r | ⟨q, hq, -⟩
          · exact r
          · exact absurd hq List.not_mem_nil
        · have ey := finRegs_jumpOpR b (ring b) r
          subst ey
          rcases hrub with r' | d
          · exact r'
          · exact absurd d nd'
      rcases Wn y hm with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact hND y (by have := P.nedLt y h1; omega) (P.nedUndef y h1)
          (fun a ha hm' => absurd (h2 a ha hm') List.not_mem_nil)
      · exact fresh y h1 h2
    · simp [eF, jumpOpR_noJmp] at hj
  · -- live at the entry: the old blocks
    have hl : Live (unpM g) e y := by
      refine live_frame_in (L := g.bo) ?_ (fun x hx => old x (Or.inl (by omega)) (by omega)) ho P.ent
      intro x b0 _ hb j hj
      rw [getUg] at hb
      obtain ⟨b1, hb1, rfl⟩ := Option.map_eq_some_iff.mp hb
      simp only [renBlob, getJmps_renFin, List.mem_map] at hj
      obtain ⟨j1, hj1, rfl⟩ := hj
      exact P.jmpLt x b1 j1 hb1 hj1
    exact hND y (by have := P.liveLt y hl; omega) (N y hl) hn

/-- **`PesStart` from `PesOpen` and the need's facts** (track O49i): at the end of `+soft-done` its
invariant holds with no call left (`softDone_inv`); the baked immediates in front of the entry read
nothing.  So the entry has a block (below `bo` by `PesOpen.labLt`), `unproxy` fixes every register
from `re` on, and a register live at the entry was live there before the immediates, so below `re`.
(`defFirst_finishLFCS2_of` gives the need's facts from the fresh input need and `BakeRegs`.) -/
theorem pesStart_of {ned : Need} {e : Nat} {g3 g4 : Comp.Gen Map} {A : List Pole} {u : Unit}
    (I : SoftInv e [] g3) (h : addOps e A g3 = some (u, g4)) (hA : ∀ op ∈ A, aliasReads op = [])
    (P : PesOpen ned g4) (hd : Distinct ned) (hlt : ∀ y, NMem ned y → y < g4.re)
    (hu : ∀ y, NMem ned y → unproxy g4.cond y = y) : PesStart ned e g4 := by
  obtain ⟨b, hb, rfl⟩ := addOps_spec h I.drop
  have ent : e < g3.bo := P.labLt e _ (by rw [HoonMap.get_put, if_pos rfl])
  refine ⟨P, hd, hlt, hu, ent, fun y hy => I.unp y (Or.inl hy), fun y hl => ?_⟩
  have hP := prep_mapVals (prep_put (A := A) hb) (unproxy g3.cond)
  have hl' : Live (mapVals (renBlob (unproxy g3.cond)) (HoonMap.put g3.blocks e (pre A b))) e y := hl
  rcases live_prep hP (K := fun _ _ => False) (fun _ _ h => h.elim) hl' with h' | ⟨k, h'⟩
  · exact (I.live_nil h'.live).1
  · exfalso
    try simp only at h'
    split at h'
    · obtain ⟨x, -, hx⟩ := opsRF_ren_back _ h'
      exact not_opsRF_of_reads A hA x hx
    · simp [OpsRF] at h'

/-- **`+soft-done`'s loop raises `re` and keeps `GI`** (`gm_softEmit` at each entry). -/
theorem gm_softDoneL (o : Nat) : ∀ l : List (Nat × SoftCall), GM o (softDoneL softEmit l : CM Map Unit)
  | [] => by simp only [softDoneL]; exact GM.pure' ()
  | (x, s) :: rest => by simp only [softDoneL]; exact GM.bind' (gm_softEmit x s) fun _ => gm_softDoneL o rest

/-- `+soft-done` raises `re`. -/
theorem softDone_re {tapS : Map SoftCall → List (Nat × SoftCall)} {g3 : GenSf Map} {g3' : Comp.Gen Map}
    (hs : softDone softEmit tapS g3 = some g3') : g3.g.re ≤ g3'.re := by
  unfold softDone at hs
  split at hs
  · simp only [Option.some.injEq] at hs; subst hs; exact Nat.le_refl _
  · obtain ⟨⟨x, g'⟩, h, rfl⟩ := Option.map_eq_some_iff.mp hs
    exact (gm_softDoneL 0 _).re _ _ _ h

/-- **The baked need of a distinct need** (`BakeRegs`): distinct, with registers of the need. -/
theorem bake_need {bake : Need → Need × List (Nat × Noun)} (hB : BakeRegs bake) {n : Need} (hd : Distinct n) :
    Distinct (bake n).1 ∧ ∀ y, NMem (bake n).1 y → NMem n y := by
  have hn := (Formalization.Compiler.distinct_iff_nodup n).mp hd
  refine ⟨(Formalization.Compiler.distinct_iff_nodup _).mpr (List.nodup_iff_count.mpr fun y => ?_), fun y hy => ?_⟩
  · have := hB n y
    have := List.nodup_iff_count.mp hn y
    omega
  · have h1 := List.count_pos_iff.mpr ((mem_flatten _ y).mpr hy)
    have := hB n y
    exact (mem_flatten _ y).mp (List.count_pos_iff.mp (by omega))

end Pes

#check @live_frame_in
#check @finIn_jumpOpR
#check @finRegs_jumpOpR
#check @dfPes_of
#check @pesStart_of
#check @gm_softDoneL
#check @softDone_re
#check @bake_need

end Raw
end SkaModel
end Formalization
