import lemmas.RunS.RunBlkCel
import lemmas.Total.WalkPreNRest

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# The cell guard at mono `&`: the three texts, and that they are enough (track RN1, run 45, 2026-12-23)

The field `cel` of track TOT's `PreOptRest` (`lemmas/Total/WalkPreNRest.lean`) has two cases: a `%hed` / `%tal`
of a register is behind a `%cel` of it in its own body (track W's `OpsCel`, `lemmas/RunS/RunBlkCel.lean`), or
the block is a body of `+mono-try-call` (`monoTryLoop`, `lemmas/Run/Model/Ska/CompDirectM.lean` 52 to 73:
`[~ [hed r rh] [tal r rt] (mov r rn) %hop oh]`, jumped to only by the yes jump of the `%clq r` that the loop
writes over it).  Of the second case TOT's text reads six facts of the block `o` and its register `r`:
T1 `o ≠ 0`; T2 `o` is not `then.nex`; T3 `r` is no parameter of `o`; T4 `r` is no register of an entry of the
need at `o`; T5 no earlier op of the body writes `r`; T6 every edge into `o` is a `%clq` on `r` whose no jump
goes elsewhere.

EXECUTED (harnesses H88, H89 of the track's scratch `relink`, both modes): a mono block is FROZEN once written
(the same block behind every sub-run: 43,519 of 43,519), no goal names one (the block of a goal's target and of
every entry of a goal's need has every split guarded in its own body: 28,210 and 5,471, 0 false), no new block
jumps to one, the block that jumps to one keeps its terminator, its register is no proxy.

THE TEXTS (accepted by the coordinator, 12-23 14:50).  This file STATES them and proves the end; no site of the
walk is paid here, and none of the three is a field of the law yet.

* **(G)**, the one goal-side clause, `CelG s laz th`: the block of the target and of every entry of the need is
  `OpsCel` (`CelLab`).  To be two fields of `OwnG` (`RunLaw.lean`), which `GoalN.own` and `Post.own.g` carry.
  Pays T2 and T4, and is the side condition of the kit of (M).
* **(K)**, a frame clause of `PostN0`, `CelKeep sa sb`: an old block that is `OpsCel` stays so.  Pays no T: a
  site emits a jump to the goal's target in a later state than the one where it has (G).
* **(M)**, state-only, to be a second field of `BlkShape` beside W's `cel`, `MonoC s`: every block is `OpsCel`,
  or it has no parameter, its body is a mono body of `r` none of whose ops writes `r`, `r` is no proxy, and every
  jump of the state to it is the yes jump of a `%clq` on `r` whose no jump goes elsewhere.  Pays T3, T5, T6.

**`monoC_celText`: (M), (G) of what is handed back, W's `pdef` and "the label 0 names no block" give the field
`cel` of `PreOptRest` word for word.**  So the three texts are enough.

This leaf imports `lemmas/Total` and is NOT imported by `lemmas/RunS/All.lean`.
-/

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.Compiler (TreapMap)
open Lazy

set_option linter.unusedSectionVars false

/-! ## The texts -/

/-- The body of the block at `o`, if there is one, has every split guarded in itself. -/
def CelLab (s : GenSf TM) (o : Nat) : Prop := ∀ b, HoonMap.get s.g.blocks o = some b → OpsCel b.body

/-- **(G)**: no goal names a block with an unguarded split. -/
structure CelG (s : GenSf TM) (laz : Lazy LS) (th : Jmp) : Prop where
  thC : CelLab s th.there
  entC : ∀ q ∈ entries (A 0) laz whole, CelLab s q.o

/-- **(K)**: an old block whose splits are guarded stays so. -/
def CelKeep (sa sb : GenSf TM) : Prop := ∀ o, o < sa.g.bo → CelLab sa o → CelLab sb o

/-- The block `b` at `o` is a block of `+mono-try-call` that nothing was put in front of. -/
def MonoAt (s : GenSf TM) (o : Nat) (b : Blob) : Prop :=
  b.par = [] ∧ ∃ r, MonoBodyAt r b.body ∧ (∀ q ∈ b.body, Opt.aliasDst q ≠ some r) ∧
    HoonMap.get s.g.cond r = none ∧
    ∀ o' b' j, HoonMap.get s.g.blocks o' = some b' → j ∈ Opt.getJmps b'.fin → j.there = o →
      ∃ z w, b'.fin = Termin.clq r z w ∧ w.there ≠ o

/-- **(M)**: every block has its splits guarded in its own body, or is a block of `+mono-try-call`. -/
def MonoC (s : GenSf TM) : Prop := ∀ o b, HoonMap.get s.g.blocks o = some b → OpsCel b.body ∨ MonoAt s o b

/-! ## The end -/

/-- A mono body is not guarded in itself: its first op is a split. -/
theorem MonoBodyAt.not_opsCel {r : Nat} {M : List Pole} (h : MonoBodyAt r M) : ¬ OpsCel M := by
  intro hc
  obtain ⟨rh, rt, -, -, -, h | ⟨rn, -, h⟩⟩ := h <;> subst h
  · obtain ⟨j, hj, -⟩ := hc 0 (Pole.hed r rh) r rfl rfl
    omega
  · obtain ⟨j, hj, -⟩ := hc 0 (Pole.hed r rh) r rfl rfl
    omega

/-- The register that an op of a mono body of `r` takes apart is `r`. -/
theorem MonoBodyAt.split {r : Nat} {M : List Pole} (h : MonoBodyAt r M) {i : Nat} {p : Pole} {d : Nat}
    (hp : M[i]? = some p) (hd : splitOf p = some d) : d = r := by
  obtain ⟨rh, rt, -, -, -, h | ⟨rn, -, h⟩⟩ := h <;> subst h
  · rcases i with _ | _ | i
    · simp at hp; subst hp; simpa [splitOf] using hd.symm
    · simp at hp; subst hp; simpa [splitOf] using hd.symm
    · simp at hp
  · rcases i with _ | _ | _ | i
    · simp at hp; subst hp; simpa [splitOf] using hd.symm
    · simp at hp; subst hp; simpa [splitOf] using hd.symm
    · simp at hp; subst hp; simp [splitOf] at hd
    · simp at hp

theorem splitReg_eq (p : Pole) : Glue.splitReg p = splitOf p := by cases p <;> rfl

/-- **The texts are enough: the field `cel` of `PreOptRest`, word for word**, from (M), (G) of what is handed
back (in the form of the entry list), W's `pdef`, and "the label 0 names no block" (`TermOK`). -/
theorem monoC_celText {s : GenSf TM} {nex : NextL LS} (hB : BlkCel s) (hM : MonoC s)
    (h0 : HoonMap.get s.g.blocks 0 = none) (hth : CelLab s nex.th.there)
    (hent : ∀ e ∈ nex.laz.ents, CelLab s e.o) :
    ∀ o b i p r, HoonMap.get s.g.blocks o = Option.some b →
      (b.body.map (renPole (unproxy s.g.cond)))[i]? = Option.some p → Glue.splitReg p = Option.some r →
      (∃ j : Nat, j < i ∧ (b.body.map (renPole (unproxy s.g.cond)))[j]? = Option.some (Pole.cel r) ∧
        ∀ l, j < l → l < i → ∀ q, (b.body.map (renPole (unproxy s.g.cond)))[l]? = Option.some q →
          Opt.aliasDst q ≠ Option.some r) ∨
      (o ≠ 0 ∧ o ≠ nex.th.there ∧ r ∉ b.par.map (unproxy s.g.cond) ∧ r ∉ Total.entRegs nex o ∧
        (∀ l, l < i → ∀ q, (b.body.map (renPole (unproxy s.g.cond)))[l]? = Option.some q →
          Opt.aliasDst q ≠ Option.some r) ∧
        ∀ o' b' j, HoonMap.get s.g.blocks o' = Option.some b' → j ∈ Opt.getJmps b'.fin → j.there = o →
          ∃ s1 z w, b'.fin = Termin.clq s1 z w ∧ unproxy s.g.cond s1 = r ∧ w.there ≠ o) := by
  intro o b i p r hb hp hs
  rw [splitReg_eq] at hs
  rw [List.getElem?_map] at hp
  cases hp0 : b.body[i]? with
  | none => rw [hp0] at hp; cases hp
  | some p0 =>
    rw [hp0] at hp
    cases hp
    rw [splitOf_renPole] at hs
    cases hd : splitOf p0 with
    | none => rw [hd] at hs; cases hs
    | some d =>
      rw [hd] at hs
      cases hs
      -- a definition of the block is no proxy
      have hdst : ∀ l q0 d0, b.body[l]? = some q0 → Opt.aliasDst q0 = some d0 → HoonMap.get s.g.cond d0 = none :=
        fun l q0 d0 hq0 hd0 =>
          hB.pdef o b hb d0 (List.mem_append_right _ (List.mem_filterMap.2 ⟨q0, List.mem_of_getElem? hq0, hd0⟩))
      rcases hM o b hb with hc | ⟨hpar, r0, hmono, hw, hrn, hedge⟩
      · left
        obtain ⟨j, hj, hcel, hno, m, q, hm, hq, hqd⟩ := hc i p0 d hp0 hd
        have hdn : HoonMap.get s.g.cond d = none := hdst m q d hq hqd
        rw [unproxy_noPx hdn]
        refine ⟨j, hj, by rw [List.getElem?_map, hcel]; simp [renPole, unproxy_noPx hdn], ?_⟩
        intro l hl1 hl2 q' hq' he
        rw [List.getElem?_map] at hq'
        cases hq0 : b.body[l]? with
        | none => rw [hq0] at hq'; cases hq'
        | some q0 =>
          rw [hq0] at hq'
          cases hq'
          rw [aliasDst_renPole'] at he
          cases hd0 : Opt.aliasDst q0 with
          | none => rw [hd0] at he; cases he
          | some d0 =>
            rw [hd0] at he
            simp only [Option.map_some, Option.some.injEq, unproxy_noPx (hdst l q0 d0 hq0 hd0)] at he
            exact hno l hl1 hl2 q0 hq0 (by rw [hd0, he])
      · right
        have e : d = r0 := hmono.split hp0 hd
        subst e
        rw [unproxy_noPx hrn]
        have hnc : ¬ CelLab s o := fun h => hmono.not_opsCel (h b hb)
        refine ⟨fun e0 => ?_, fun e0 => hnc (e0 ▸ hth), by rw [hpar]; simp, fun hm => ?_, ?_, ?_⟩
        · rw [e0, h0] at hb; cases hb
        · unfold Total.entRegs at hm
          obtain ⟨e, he, -⟩ := List.mem_flatMap.1 hm
          obtain ⟨he1, he2⟩ := List.mem_filter.1 he
          have : e.o = o := by simpa using he2
          exact hnc (this ▸ hent e he1)
        · intro l _ q' hq' he
          rw [List.getElem?_map] at hq'
          cases hq0 : b.body[l]? with
          | none => rw [hq0] at hq'; cases hq'
          | some q0 =>
            rw [hq0] at hq'
            cases hq'
            rw [aliasDst_renPole'] at he
            cases hd0 : Opt.aliasDst q0 with
            | none => rw [hd0] at he; cases he
            | some d0 =>
              rw [hd0] at he
              simp only [Option.map_some, Option.some.injEq, unproxy_noPx (hdst l q0 d0 hq0 hd0)] at he
              exact hw q0 (List.mem_of_getElem? hq0) (by rw [hd0, he])
        · intro o' b' j hb' hj hjo
          obtain ⟨z, w, hf, hwo⟩ := hedge o' b' j hb' hj hjo
          exact ⟨d, z, w, hf, unproxy_noPx hrn, hwo⟩

/-- **The three fields that are left at mono `&`** from the texts, W's `BlkCel` (`proxy`) and the field `view`
(track V). -/
theorem preOptRest_of {s : GenSf TM} {nex : NextL LS} (hB : BlkCel s) (hM : MonoC s)
    (h0 : HoonMap.get s.g.blocks 0 = none) (hth : CelLab s nex.th.there)
    (hent : ∀ e ∈ nex.laz.ents, CelLab s e.o)
    (hview : Total.GInv (fun _ => False) (Total.preView nex s) 0) : Total.PreOptRest nex s :=
  ⟨hB.proxyText, hview, monoC_celText hB hM h0 hth hent⟩

end Formalization.SkaModel.RunSpec

#print axioms Formalization.SkaModel.RunSpec.monoC_celText
#print axioms Formalization.SkaModel.RunSpec.preOptRest_of
