import lemmas.Total.KerfProof
import lemmas.Opt.CelLazy

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# (CEL-U) behind `+kerf`: `CelMono` from the walk's premise and ONE clause about the entries (track OPT, run three)

`CelMono` (`lemmas/Opt/GapStatic.lean`): behind `+kerf` of a walk at mono `&`, the view through `unproxy` has an
all-blocks cell annotation with nothing at the block of `+kerf`.  `+kerf` emits its block (empty body, the hop to
`then.nex`) and puts ops in FRONT of blocks (`+kern`: `+sure-require-look`, then `+kern-need` from the register
of the subject or a new proxy of it).  So a body behind is `front ++ body of the walk`:

* the front passes the checker of the cell guard (`kernNeed_sp`, the state invariant `FrontC` of
  `lemmas/Opt/CelLazy.lean`, kept here by `kernGate_front`, `kern_front`, `kerf_front`); its destinations are
  distinct and no proxy (`WSh.perm`, `WSh.fresh` of the totality track's `kerf_sh`);
* the body of the walk has the walk field `PreOpt.cel`: the in-body guard, or (the blocks of `+mono-try-call`) "no
  parameter, no write before, every jump into the block is the yes edge of a `%clq` of the register".  The second
  case survives a front only if the front does not WRITE the register, and the front of block `k` writes the
  registers of the entries of the need at `k`.  Nothing of `PreOpt` excludes that for a block that is not reached
  from block 0 (for a reached block `PreOpt.view.first` would), so it is ONE NAMED CLAUSE:

  **`CelEnt` (NAMED, NOT PROVED; owner: the walk's track)**: at the end of the walk at mono `&`, a `%hed` / `%tal`
  of a register of an entry of the need AT ITS OWN BLOCK is behind a `%cel` of the register in its own body.
  (Equivalently: the second case of `PreOpt.cel` with one more conjunct `r ∉ entRegs nex o`.)  Rows (EXECUTED, the
  25 sets, `OPT celEnt` at u-W): see the report of the track.

* **`celMono_of : WalkPre → CelEnt → QRetO.CelMono`**.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization
namespace SkaModel
namespace Opt

open Nock Formalization.SkaModel.Comp Formalization.SkaModel.Total
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.RunSpec
open Formalization.SkaModel.Glue Formalization.SkaModel.Path Formalization.Compiler Formalization.Hoon
open Lazy

/-! ## The fronts of `+kerf` -/

theorem proxy_blocks {r o p : Nat} {g g' : Comp.Gen TM} (h : proxy r o g = some (p, g')) :
    g'.blocks = g.blocks := by
  unfold proxy at h
  have h' : (if g.drop = true then some (g.re, { g with re := g.re + 1 })
      else (HoonMap.get g.tags o).map fun tag =>
        (g.re, { g with re := g.re + 1, cond := HoonMap.put g.cond g.re (r, tag) })) = some (p, g') := h
  by_cases hd : g.drop = true
  · rw [if_pos hd] at h'
    cases h'
    rfl
  · rw [if_neg hd] at h'
    obtain ⟨tag, -, et⟩ := Option.map_eq_some_iff.mp h'
    cases et
    rfl

/-- The gate of `+kern` keeps the fronts. -/
theorem kernGate_front {u : Nat → Nat} {g0 : Comp.Gen TM} {r o l : Nat} {sur : Sure LS} {g g' : Comp.Gen TM}
    {un : Unit} (h : kernGate r o l sur g = some (un, g')) (hF : FrontC u g0 g) : FrontC u g0 g' := by
  unfold kernGate at h
  obtain ⟨⟨ned, lop⟩, g1, e1, h⟩ := bindC_some h
  obtain ⟨hg1, -⟩ := sureRequireLook_sh sur g g1 ned lop e1
  have hlop := sureRequireLook_nosplit sur g g1 ned lop e1
  have F1 : FrontC u g0 g1 := hF.same (by rw [hg1])
  have h : (if ned = Need.none then (pure () : CM TM Unit) else do
      addOps l lop
      let src ← (if l = o then pure r else proxy r l : CM TM Nat)
      let ops ← kernNeed src ned
      addOps l ops) g1 = some (un, g') := h
  by_cases hn : ned = Need.none
  · rw [if_pos hn] at h
    cases h
    exact F1
  · rw [if_neg hn] at h
    obtain ⟨u2, g2, e2, hB⟩ := bindC_some h
    have F2 := F1.ops (condS_nosplit u hlop) e2
    obtain ⟨src, g3, e3, hC⟩ := bindC_some hB
    have F3 : FrontC u g0 g3 := by
      by_cases ho : l = o
      · rw [if_pos ho] at e3
        cases e3
        exact F2
      · rw [if_neg ho] at e3
        exact F2.same (proxy_blocks e3)
    obtain ⟨ops, g4, e4, hD⟩ := bindC_some hC
    obtain ⟨hg4, -⟩ := kernNeed_sh e4
    have F4 : FrontC u g0 g4 := F3.same (by rw [hg4])
    exact F4.ops (kernNeed_sp u e4) hD

theorem walkEntsK_front {u : Nat → Nat} {g0 : Comp.Gen TM} {r o : Nat} :
    ∀ (es : List (LazyEnt LS)) (g g' : Comp.Gen TM) (un : Unit),
      walkEnts (kernGate r o) es g = some (un, g') → FrontC u g0 g → FrontC u g0 g'
  | [], g, g', un, h, hF => by
    cases h
    exact hF
  | e :: rest, g, g', un, h, hF => by
    simp only [walkEnts] at h
    obtain ⟨u1, g1, e1, h⟩ := bindC_some h
    exact walkEntsK_front rest g1 g' un h (kernGate_front e1 hF)

/-- `+kern` keeps the fronts. -/
theorem kern_front {u : Nat → Nat} {o r : Nat} {laz : Lazy LS} {g g' : Comp.Gen TM}
    (h : kern o laz g = some (r, g')) : FrontC u { g with re := g.re + 1 } g' := by
  unfold kern at h
  obtain ⟨r0, g1, e1, h⟩ := bindC_some h
  cases e1
  obtain ⟨gg, g2, e2, h⟩ := bindC_some h
  cases e2
  have h : (if g.drop = true then (pure g.re : CM TM Nat) else do
      walkLazy (kernGate g.re o) o laz
      pure g.re) { g with re := g.re + 1 } = some (r, g') := h
  by_cases hd : g.drop = true
  · rw [if_pos hd] at h
    cases h
    exact frontC_refl u _
  · rw [if_neg hd] at h
    obtain ⟨un, g3, e3, h⟩ := bindC_some h
    cases h
    unfold walkLazy at e3
    obtain ⟨u1, g4, e4, h⟩ := bindC_some e3
    exact walkEntsK_front laz.ents g4 _ un h (kernGate_front e4 (frontC_refl u _))

/-- **`+kerf` keeps the fronts**: every block behind it is a block of the state with the block of `+kerf`, with a
front that passes the checker. -/
theorem kerf_front {u : Nat → Nat} {nex : NextL LS} {g g' : Comp.Gen TM} {p : Nat × Nat}
    (h : kerf nex g = some (p, g')) (hd : g.drop = false) :
    FrontC u { g with re := g.re + 1, bo := g.bo + 1,
                      blocks := HoonMap.put g.blocks g.bo ⟨[], [], Termin.hop nex.th⟩ } g' := by
  unfold kerf at h
  obtain ⟨o, g1, e1, h⟩ := bindC_some h
  obtain ⟨rfl, rfl⟩ := emit_sh e1 hd
  obtain ⟨r, g2, e2, h⟩ := bindC_some h
  cases h
  exact kern_front e2

/-! ## Lists -/

theorem splitReg_mem {p : Pole} {x : Nat} (h : Glue.splitReg p = some x) : x ∈ poleRegs p := by
  cases p <;> simp_all [Glue.splitReg, poleRegs]

/-- The in-body guard of a split in a front, read in the whole body. -/
theorem guard_app_left {a b : List Pole} (ha : GuardIn a) {i : Nat} {p : Pole} {s : Nat} (hi : i < a.length)
    (hp : (a ++ b)[i]? = some p) (hs : Glue.splitReg p = some s) :
    ∃ j : Nat, j < i ∧ (a ++ b)[j]? = some (Pole.cel s) ∧
      ∀ l, j < l → l < i → ∀ q, (a ++ b)[l]? = some q → aliasDst q ≠ some s := by
  rw [List.getElem?_append_left hi] at hp
  obtain ⟨j, hj, hjc, hjw⟩ := ha i p s hp hs
  refine ⟨j, hj, by rw [List.getElem?_append_left (by omega)]; exact hjc, fun l hl hli q hq => ?_⟩
  rw [List.getElem?_append_left (by omega)] at hq
  exact hjw l hl hli q hq

/-- The in-body guard of a split of the old body, read behind a front. -/
theorem guard_app_right {a b : List Pole} {i s : Nat} (hi : a.length ≤ i)
    (h : ∃ j : Nat, j < i - a.length ∧ b[j]? = some (Pole.cel s) ∧
      ∀ l, j < l → l < i - a.length → ∀ q, b[l]? = some q → aliasDst q ≠ some s) :
    ∃ j : Nat, j < i ∧ (a ++ b)[j]? = some (Pole.cel s) ∧
      ∀ l, j < l → l < i → ∀ q, (a ++ b)[l]? = some q → aliasDst q ≠ some s := by
  obtain ⟨j, hj, hjc, hjw⟩ := h
  refine ⟨j + a.length, by omega, by rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel]; exact hjc,
    fun l hl hli q hq => ?_⟩
  rw [List.getElem?_append_right (by omega)] at hq
  exact hjw _ (by omega) (by omega) q hq

/-! ## The end -/

/-- **(CEL-ENT), NAMED, NOT PROVED** (owner: the walk's track; to be a conjunct of the second case of the walk
field `PreOpt.cel`): at the end of the walk at mono `&`, seen through `unproxy`, a `%hed` / `%tal` of a register
of an entry of the need at its own block is behind a `%cel` of the register in its own body, with no write of
the register between. -/
def CelEnt : Prop :=
  ∀ (env : CallEnv) (code : Bell → Option Nomm) (nm : Nomm) (nex : NextL LS) (s1 : GenSf TM),
    EnvStat env (sndOf code) → (∀ k, k ∈ callB nm → Drv.sockNorm k.less = true) →
    Hinted env.cod nm → CalledM env nm → Axis10 nm →
    runModel true env (sndOf code) Option.none nm CGoalL.done [] (GenSf.ofGen gen0) = some (nex, s1) →
    ∀ o b i p r, HoonMap.get s1.g.blocks o = some b →
      (b.body.map (renPole (unproxy s1.g.cond)))[i]? = some p → Glue.splitReg p = some r →
      r ∈ entRegs nex o →
      ∃ j : Nat, j < i ∧ (b.body.map (renPole (unproxy s1.g.cond)))[j]? = some (Pole.cel r) ∧
        ∀ l, j < l → l < i → ∀ q, (b.body.map (renPole (unproxy s1.g.cond)))[l]? = some q →
          aliasDst q ≠ some r

/-- **(CEL-U) behind `+kerf`** from the walk's premise and the clause about the entries. -/
theorem celMono_of (hW : WalkPre) (hE : CelEnt) : QRetO.CelMono := by
  intro env code nm nex s1 s2 o sub hes hno hh hc hx e1 e2
  have hsnd := sndOK_sndOf code
  have hP := hW env code nm nex s1 hes hno hh hc hx e1
  have hEnt := hE env code nm nex s1 hes hno hh hc hx e1
  obtain ⟨nex', s1', e1', post⟩ := runBodyM_ret hsnd hh hc hx
  rw [e1] at e1'
  cases e1'
  have hs1 : NoPart s1 := fun l => by rw [(unary_noSoft e1 e2).2.1]; exact HoonMap.get_empty l
  have hd1 : s1.g.drop = false := by rw [post.keeps.g.keep.drop]; rfl
  obtain ⟨p, g2, eq, kR, hp, -, -, -⟩ := kerf_retF (nex := nex) post.need.look0L post.need.regsL
    (fun e he => ((post.need.tag e he).1 (hs1 e.o)).2.1.blk)
    (fun e he => ((post.need.tag e he).1 (hs1 e.o)).1) post.th.hop
  have e2' : kerfS nex s1 = some (p, ⟨g2, s1.soft, s1.sofp⟩) := by
    rw [kerfS_lift nex s1 hs1]; simp [Comp.liftS, eq]
  rw [e2] at e2'
  cases e2'
  cases hp
  obtain ⟨-, P, FA, hWs⟩ := kerf_sh eq hd1 (fun k e hk => (hP.regs.2.2 k e hk).1)
  have F := kerf_front (u := unproxy g2.cond) eq hd1
  show QRetO.CelFront g2 s1.g.bo
  refine QRetO.celFront_of_local ?_
  -- `cond` behind `+kerf` (as in `kerfMid`)
  have cond2 : ∀ x, x < s1.g.re → HoonMap.get g2.cond x = HoonMap.get s1.g.cond x := by
    intro x hx
    cases hc1 : HoonMap.get s1.g.cond x with
    | some e => exact hWs.condOld x e hc1
    | none =>
      cases hc2 : HoonMap.get g2.cond x with
      | none => rfl
      | some e =>
        rcases hWs.condNew x e hc2 with h1 | ⟨h1, -⟩
        · have h1' : HoonMap.get s1.g.cond x = some e := h1
          rw [hc1] at h1'
          cases h1'
        · have h1' : s1.g.re + 1 ≤ x := h1
          omega
  have rho : ∀ x, x < s1.g.re → unproxy g2.cond x = unproxy s1.g.cond x := fun x hx => unproxy_congr (cond2 x hx)
  have rho1_lt : ∀ x, x < s1.g.re → unproxy s1.g.cond x < s1.g.re := by
    intro x hx
    cases h : HoonMap.get s1.g.cond x with
    | none => rw [unproxy_none h]; exact hx
    | some e =>
      have : unproxy s1.g.cond x = e.1 := by simp [unproxy, h]
      rw [this]
      exact (hP.regs.2.2 x e h).2
  have parlt : ∀ k b, HoonMap.get s1.g.blocks k = some b → ∀ x ∈ b.par, x < s1.g.re := fun k b h x hx =>
    hP.regs.1 k b h x (List.mem_append_left _ hx)
  have bodylt : ∀ k b, HoonMap.get s1.g.blocks k = some b → ∀ op ∈ b.body, ∀ x ∈ poleRegs op, x < s1.g.re :=
    fun k b h op hop x hx => hP.regs.2.1 k b h x (List.mem_append_left _ (List.mem_flatMap.2 ⟨op, hop, hx⟩))
  have finlt : ∀ k b, HoonMap.get s1.g.blocks k = some b → ∀ x ∈ finRegs b.fin, x < s1.g.re := fun k b h x hx =>
    hP.regs.2.1 k b h x (List.mem_append_right _ hx)
  have ren2 : ∀ k b, HoonMap.get s1.g.blocks k = some b → renBlob (unproxy g2.cond) (addB (P k) b) =
      ⟨b.par.map (unproxy s1.g.cond),
        (P k).map (renPole (unproxy g2.cond)) ++ b.body.map (renPole (unproxy s1.g.cond)),
        renFin (unproxy s1.g.cond) b.fin⟩ := by
    intro k b h
    simp only [renBlob, addB, List.map_append]
    rw [List.map_congr_left (fun x hx => rho x (parlt k b h x hx)),
      List.map_congr_left (fun op hop => renPole_congr _ _ op (fun x hx => rho x (bodylt k b h op hop x hx))),
      renFin_congr _ _ b.fin (fun x hx => rho x (finlt k b h x hx))]
  have needlt : ∀ x ∈ needRegs nex, x < s1.g.re := by
    intro x hx
    rcases List.mem_append.1 hx with hx | hx
    · exact post.need.regs.2 x hx
    · obtain ⟨e, he, hxe⟩ := List.mem_flatMap.1 hx
      exact (post.need.ents.1 e he).regs.2 x hxe
  have needfix : ∀ x ∈ needRegs nex, unproxy g2.cond x = x := fun x hx => by
    rw [rho x (needlt x hx)]; exact unproxy_none (hP.need.2 x hx)
  have RAsub : ∀ k x, x ∈ (if k = s1.g.bo then flattenNeed nex.laz.sure.ned else []) ++ entRegsL nex.laz.ents k →
      x ∈ needRegs nex := by
    intro k x hx
    rcases List.mem_append.1 hx with hx | hx
    · by_cases hk : k = s1.g.bo
      · rw [if_pos hk] at hx; exact List.mem_append_left _ hx
      · rw [if_neg hk] at hx; cases hx
    · obtain ⟨e, he, -, hxe⟩ := mem_entRegsL.1 hx
      exact List.mem_append_right _ (List.mem_flatMap.2 ⟨e, he, hxe⟩)
  have dfix : ∀ k x, x ∈ dsts (P k) → unproxy g2.cond x = x := by
    intro k x hx
    rcases List.mem_append.1 ((hWs.perm k).subset hx) with h1 | h1
    · exact needfix x (RAsub k x h1)
    · exact unproxy_none (hWs.fresh k x h1).2.2
  have dpk : ∀ k, dsts ((P k).map (renPole (unproxy g2.cond))) = dsts (P k) := fun k => by
    rw [dsts_ren]; exact map_fix (dfix k)
  have RAnd : ∀ k, ((if k = s1.g.bo then flattenNeed nex.laz.sure.ned else []) ++ entRegsL nex.laz.ents k ++
      FA k).Nodup := by
    intro k
    rw [List.nodup_append]
    refine ⟨?_, hWs.fnd k, fun x hx y hy e => ?_⟩
    · refine hP.need.1.sublist (List.Sublist.append ?_ (filter_flatMap_sublist _ _ _))
      by_cases hk : k = s1.g.bo
      · rw [if_pos hk]; exact List.Sublist.refl _
      · rw [if_neg hk]; exact List.nil_sublist _
    · have h1 := needlt x (RAsub k x hx)
      have h2 : s1.g.re + 1 ≤ y := (hWs.fresh k y hy).1
      omega
  -- the local form, block by block
  intro k c i q s hc hq hs
  obtain ⟨b2, hb2, rfl⟩ := Option.map_eq_some_iff.mp hc
  obtain ⟨b00, K, h00, eK, cK⟩ := F k b2 hb2
  have hb2' := hWs.blocks k
  rw [hb2, h00] at hb2'
  have eP : b2 = addB (P k) b00 := Option.some.inj hb2'
  have eKK : K = P k := by
    have e : K ++ b00.body = P k ++ b00.body := by
      have e1 : (addB K b00).body = (addB (P k) b00).body := by rw [← eK, ← eP]
      exact e1
    exact List.append_cancel_right e
  subst eKK
  subst eP
  have ndP : (dsts (P k)).Nodup := (hWs.perm k).nodup_iff.2 (RAnd k)
  have G : GuardIn ((P k).map (renPole (unproxy g2.cond))) := guardIn_of_splitsIn (cK ndP (dfix k) _)
  have h00' : HoonMap.get (HoonMap.put s1.g.blocks s1.g.bo ⟨[], [], Termin.hop nex.th⟩) k = some b00 := h00
  rw [HoonMap.get_put] at h00'
  by_cases hk : k = s1.g.bo
  · -- the block of `+kerf`: its body is its front
    rw [if_pos hk] at h00'
    cases h00'
    have ebody : (renBlob (unproxy g2.cond) (addB (P k) ⟨[], [], Termin.hop nex.th⟩)).body =
        (P k).map (renPole (unproxy g2.cond)) := by
      show ((P k) ++ []).map (renPole (unproxy g2.cond)) = _
      rw [List.append_nil]
    rw [ebody] at hq ⊢
    exact Or.inl (G i q s hq hs)
  · rw [if_neg hk] at h00'
    simp only [ren2 k b00 h00'] at hq ⊢
    by_cases hi : i < ((P k).map (renPole (unproxy g2.cond))).length
    · exact Or.inl (guard_app_left G hi hq hs)
    · have hi' := Nat.le_of_not_lt hi
      have hq' : (b00.body.map (renPole (unproxy s1.g.cond)))[i - ((P k).map (renPole (unproxy g2.cond))).length]? =
          some q := by
        rw [List.getElem?_append_right hi'] at hq
        exact hq
      have slt : s < s1.g.re := by
        obtain ⟨op, hop, rfl⟩ := List.mem_map.1 (List.mem_of_getElem? hq')
        rw [splitReg_ren] at hs
        obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp hs
        exact rho1_lt x (bodylt k b00 h00' op hop x (splitReg_mem hx))
      rcases hP.cel k b00 _ q s h00' hq' hs with h1 | ⟨hk0, hkth, hpar, hnw, hy⟩
      · exact Or.inl (guard_app_right hi' h1)
      · by_cases hent : s ∈ entRegs nex k
        · exact Or.inl (guard_app_right hi' (hEnt k b00 _ q s h00' hq' hs hent))
        · refine Or.inr ⟨hk0, hk, hpar, ?_, ?_⟩
          · -- no write before: the front writes registers of the entries at `k` and new registers
            intro l hl q' hq2
            by_cases hl' : l < ((P k).map (renPole (unproxy g2.cond))).length
            · rw [List.getElem?_append_left hl'] at hq2
              intro hd
              have hmem : s ∈ dsts ((P k).map (renPole (unproxy g2.cond))) :=
                List.mem_filterMap.2 ⟨q', List.mem_of_getElem? hq2, hd⟩
              rw [dpk k] at hmem
              rcases List.mem_append.1 ((hWs.perm k).subset hmem) with h1 | h1
              · rw [if_neg hk, List.nil_append] at h1
                exact hent h1
              · have h2 : s1.g.re + 1 ≤ s := (hWs.fresh k s h1).1
                omega
            · rw [List.getElem?_append_right (Nat.le_of_not_lt hl')] at hq2
              exact hnw _ (by omega) q' hq2
          · -- the jumps into the block
            intro o' b' j hb' hj hjk
            obtain ⟨b3, hb3, rfl⟩ := Option.map_eq_some_iff.mp hb'
            have h3 := hWs.blocks o'
            rw [hb3] at h3
            obtain ⟨b30, h30, e30⟩ := Option.map_eq_some_iff.mp h3.symm
            have h30' : HoonMap.get (HoonMap.put s1.g.blocks s1.g.bo ⟨[], [], Termin.hop nex.th⟩) o' = some b30 := h30
            rw [HoonMap.get_put] at h30'
            have hfin : (renBlob (unproxy g2.cond) b3).fin = renFin (unproxy g2.cond) b30.fin := by
              rw [← e30]; rfl
            rw [hfin] at hj ⊢
            rw [getJmps_renFin] at hj
            obtain ⟨j0, hj0, rfl⟩ := List.mem_map.1 hj
            have hjk0 : j0.there = k := hjk
            by_cases ho' : o' = s1.g.bo
            · rw [if_pos ho'] at h30'
              cases h30'
              have ej : j0 = nex.th := by simpa [getJmps] using hj0
              rw [ej] at hjk0
              exact absurd hjk0.symm hkth
            · rw [if_neg ho'] at h30'
              obtain ⟨r1, z, w, ef, es, ne⟩ := hy o' b30 j0 h30' hj0 hjk0
              refine ⟨renJmp (unproxy g2.cond) z, renJmp (unproxy g2.cond) w, ?_, ne⟩
              rw [ef]
              show Termin.clq (unproxy g2.cond r1) _ _ = Termin.clq s _ _
              rw [rho r1 (finlt o' b30 h30' r1 (by rw [ef]; simp [finRegs])), es]

end Opt
end SkaModel
end Formalization

#check @Formalization.SkaModel.Opt.kerf_front
#check @Formalization.SkaModel.Opt.celMono_of
#print axioms Formalization.SkaModel.Opt.kerf_front
#print axioms Formalization.SkaModel.Opt.celMono_of
