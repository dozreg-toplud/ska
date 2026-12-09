import lemmas.Ska.CompHintFrame

/-!
# Spots around calls and in sequence (README Gaps 24.16)

* `copyL_noBond`: `+copy` of two lazies with no fork and no bond has none.
* `noBondH_n2_none`: **`NoBondH` of the indirect call** `[2 p q]`, the
  subject `p` not hinted (else `+past` parks the formula's need in a bond).
* `runOKGBT_sevenL`: `runOKGBQ_sevenL` (`CompLBDone.lean`) for
  `RunOKGBT` (`q`'s run handed the agreement at every trace; `p`'s
  `RunOKLB` at the entry trace).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization
namespace SkaModel
namespace Comp

open Nock Lazy

variable {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map] [HoonMapKeys Map]

/-- `+copy` of two lazies with no fork and no bond has no fork and no bond. -/
theorem copyL_noBond {first : NextL S} {second : Lazy S} {g g' : Gen Map} {nex : NextL S}
    (hf : first.laz.fork = []) (hb : first.laz.bond = []) (hf2 : second.fork = []) (hb2 : second.bond = [])
    (h : copyL first second g = some (nex, g')) : nex.laz.fork = [] ∧ nex.laz.bond = [] := by
  unfold copyL at h
  obtain ⟨oc, ge, he, h⟩ := bind_some h
  obtain ⟨laz, gf, hc, h⟩ := bind_some h
  simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  rcases first with ⟨⟨s1, f1, b1⟩, th1⟩
  simp only [fork_mk, bond_mk] at hf hb
  subst hf hb
  simp only [copyLazyL, hf2, hb2, List.isEmpty_nil, if_true] at hc
  obtain ⟨⟨ned, ops⟩, g2, -, hc⟩ := bind_some hc
  obtain ⟨u, g3, -, hc⟩ := bind_some hc
  simp only [pure_apply, Option.bind_some, bind_apply, Option.some.injEq, Prod.mk.injEq] at hc
  obtain ⟨rfl, rfl⟩ := hc
  exact ⟨rfl, rfl⟩

/-! ## `[7 p q]` for `RunOKGBT` -/

/-- **`[7 p q]` with the agreement at every trace** (`runOKGBQ_sevenL`
for `RunOKGBT`): `p` reads no goal register (`x = false`). -/
theorem runOKGBT_sevenL {lib : Lib} {N : Needs} {P : Noun → Prop} {f fb fc : Noun} (M : MinkC7 lib P f fb fc)
    {goal : CGoal S} {Qp : Wit} {g0 g1 g2 : Gen Map} {nx nex : NextL S}
    (Rq : RunOKGBT (Map := Map) lib N (Img lib P fb) fc goal g0 g1 nx)
    (Rp : RunOKLB (Map := Map) lib N P fb nx.laz nx.th Qp false g1 g2 nex)
    (hg : ∀ r, GMem goal r → r < g0.re) :
    RunOKGBT lib N P f goal g0 g2 nex :=
  runOKGBQ_sevenL M Rq Rp fun r h => by have := hg r h; have := Rq.ext.1; omega

/-! ## `DoneOK` with the agreement at every trace -/

theorem DoneOK.toT {lib : Lib} {N : Needs} {P : Noun → Prop} {f : Noun} {g0 g1 : Gen Map} {nex : NextL S}
    (D : DoneOK lib N P f g0 g1 nex) : DoneOKT lib N P f g0 g1 nex :=
  ⟨D.run.toT, D.nent, D.flat, D.clean, D.eclean⟩

/-! ## Sequences at the top: `[7 p q]`, `q` with `DoneOKT` -/

section Seq
variable {snd : Nomm → NeedOrd → Bool}

/-- What every run of `nm` under `%done` from a clean state gives. -/
def DoneAllT (lib : Lib) (N : Needs) (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (P : Noun → Prop) (f : Noun)
    (nm : Nomm) : Prop :=
  ∀ {sup : Option Nomm} {region : List Nat} {g0 g1 : Gen Map} {nex : NextL S},
    1 ≤ g0.bo → g0.drop = false → UpBelow g0 → Clear g0 → CondBelow g0 →
    runLCH env snd true sup nm CGoalL.done region g0 = some (nex, g1) → DoneOKT (S := S) lib N P f g0 g1 nex

/-- Every member of `CallTreeHU` (`callTreeHU_done`). -/
theorem doneAllT_callTreeHU (lib : Lib) {N : Needs} (env : CallEnv) {P : Noun → Prop} {x : Bool} {f : Noun}
    {nm : Nomm} (h : CallTreeHU lib env N P x f nm) : DoneAllT (S := S) (Map := Map) lib N env snd P f nm :=
  fun b0 d0 hu hcl hcb hr => (callTreeHU_done (S := S) (Map := Map) (snd := snd) lib env h b0 d0 hu hcl hcb hr).toT

/-- **A kept dynamic `stopTag` hint** (`n11dKept_doneOK`). -/
theorem doneAllT_n11dKept {lib : Lib} {N : Needs} {env : CallEnv} {P : Noun → Prop} {fh fq : Noun} {h q : Nomm}
    (Hq : LOKSFH (S := S) (Map := Map) (snd := snd) lib N env P fq q) (hcq : sixCount q ≤ 255)
    (hnq : NoBondH (S := S) (Map := Map) snd env q) (hsnd : snd q NeedOrd.this = true)
    (Hh : LOKSFH (S := S) (Map := Map) (snd := snd) lib N env P fh h) (hch : sixCount h ≤ 255)
    (hnh : NoBondH (S := S) (Map := Map) snd env h)
    {tag : Nat} (hs : hintDynamic tag = true) (hst : stopTag tag = true) (body : Noun) :
    DoneAllT (S := S) (Map := Map) lib N env snd P (n3 (A 11) (C (A tag) fh) fq) (Nomm.n11d tag h q body) :=
  fun b0 d0 hu hcl hcb hr => n11dKept_doneOK Hq hcq hnq hsnd Hh hch hnh hs hst body b0 d0 hu hcl hcb hr

/-- **`[7 p q]` under `%done`, `q` with `DoneAllT`**, for any `MinkC7` (`doneAllT_seven` at `[7 b c]`). -/
theorem doneAllT_sevenM (lib : Lib) {N : Needs} (env : CallEnv) {P : Noun → Prop} {f b c : Noun} {p q : Nomm}
    (M : MinkC7 lib P f b c)
    (hp : CallTreeHU lib env N P true b p) (Hq : DoneAllT (S := S) (Map := Map) lib N env snd (Img lib P b) c q) :
    DoneAllT (S := S) (Map := Map) lib N env snd P f (Nomm.n7 p q) := by
  intro sup region g0 g1 nex b0 d0 hu hcl hcb hr
  rw [runLCH_n7] at hr
  obtain ⟨nx, ga, h1, h2⟩ := bind_some hr
  have D := Hq b0 d0 hu hcl hcb h1
  have Rq := D.run
  have Lp := ((lokSHU_callTreeHU (S := S) (Map := Map) (snd := snd) lib (N := N) env hp).2 rfl).1
  have hj : nx.th.args = [] := by
    rcases Rq.ent with ⟨_, _, _, ha⟩ | e
    · exact ha
    · exact e.elim
  obtain ⟨⟨Q, RS⟩, hne, -, hfl, hec⟩ := Lp.run (sup := sup) (L := nx.laz) (th := nx.th) (region := region)
    (by rw [hp.sixCount]; omega) (by have := Rq.ext.2.1; omega) (Rq.ext.2.2.1.trans d0) (Rq.grow.up hu)
    (Clear.growU hcl Rq.grow) (Rq.cfr.below hcb) Rq.lo Rq.hi hj D.nent Rq.dist
    (fun x hx => ⟨by
      rcases Rq.regs x hx with e | e
      · exact e.elim
      · exact e.2, Rq.ncond x hx⟩)
    (fun e he => ⟨(Rq.labs e he).2.1, (Rq.labs e he).2.2⟩) Rq.nodup
    (fun e he => ⟨(Rq.eregs e he).1, fun x hx => ⟨((Rq.eregs e he).2 x hx).2, Rq.econd e he x hx⟩⟩)
    D.flat D.clean D.eclean h2
  exact ⟨runOKGBT_sevenL M Rq RS.toRunOKLB (fun r hr => hr.elim), hne, hfl,
    Lp.clean (L := nx.laz) D.clean h2, hec⟩

/-- **`[7 p q]` under `%done`, `q` with `DoneAllT`** (the `%7` case of
`callTreeHU_done`, `runOKGBT_sevenL`): `p` a member of `CallTreeHU`,
`q` anything whose run under `%done` gives `DoneOKT` (a kept spot,
another sequence). -/
theorem doneAllT_seven (lib : Lib) {N : Needs} (env : CallEnv) {P : Noun → Prop} {b c : Noun} {p q : Nomm}
    (hp : CallTreeHU lib env N P true b p) (Hq : DoneAllT (S := S) (Map := Map) lib N env snd (Img lib P b) c q) :
    DoneAllT (S := S) (Map := Map) lib N env snd P (n3 (A 7) b c) (Nomm.n7 p q) :=
  doneAllT_sevenM lib env (minkC7_seven lib P b c) hp Hq

/-- **The contract at the top of anything with `DoneAllT`**, traces included. -/
theorem finishLUCH_contractDoneAllT (lib : Lib) {env : CallEnv} {N : Needs} {P : Noun → Prop} {f : Noun} {nm : Nomm}
    (H : DoneAllT (S := S) (Map := Map) lib N env snd P f nm) {c : Straight Map}
    (hc : finishLUCH (S := S) env snd nm = some c) :
    c.need = NeedOrd.this ∧ ∀ s, P s → ContractFwd lib N s f [s] c ∧ ContractBwd lib N s f [s] c :=
  finishLUCH_contractGBT lib N (fun hr => (H (by simp [gen0]) rfl upBelow_gen0 clear_gen0 condBelow_gen0 hr).run) hc

end Seq

section NoBond
variable {snd : Nomm → NeedOrd → Bool} {env : CallEnv}

/-- **`NoBondH` of the indirect call**: the parts with `NoBondH`, the
subject not hinted (`+past` of the formula's need over it is the need). -/
theorem noBondH_n2_none {p q : Nomm} (hp : NoBondH (S := S) (Map := Map) snd env p)
    (hq : NoBondH (S := S) (Map := Map) snd env q) (hh : hinted env.cod p ≠ some true) :
    NoBondH (S := S) (Map := Map) snd env (Nomm.n2 p q Option.none) := by
  intro sup sur th region g0 g1 nex hr
  obtain ⟨nex0, ga, out, pro, gb, o, gc, nexF, gd, nexF', ge, nexS, gf, -, -, -, hF, hP, hS, hC⟩ :=
    runMd_n2_none (Md := lcModMH (snd := snd) env) (goal := .next (ofSure sur) th) hr
  obtain ⟨fF, bF⟩ := hq hF
  have eP : nexF' = nexF := by
    change pastL env.cod nexF p region gd = some (nexF', ge) at hP
    unfold pastL at hP
    split at hP
    · simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at hP
      exact hP.1.symm
    · cases eh : hinted env.cod p with
      | none => simp [eh] at hP
      | some b =>
        cases b with
        | true => exact absurd eh hh
        | false =>
          simp only [eh, pure_apply, Option.some.injEq, Prod.mk.injEq] at hP
          exact hP.1.symm
  subst eP
  obtain ⟨fS, bS⟩ := hp hS
  exact copyL_noBond fS bS fF bF hC

end NoBond

end Comp
end SkaModel
end Formalization
