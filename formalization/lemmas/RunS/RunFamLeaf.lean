import lemmas.RunS.RunFamDef
import lemmas.RunS.RunPrep

/-!
# The leaves of the pass of (HOME): steps that open no call and record nothing (track RN1, Fable 5.2, run 35)

`RunFamDef.lean` states the design: the family of an open call, (FAM-HOME), and a step as `FamP`.  This file
holds the first leaves of the pass over the laws, each for a kind of step that most laws are made of:

* `Fam.lt`: a register of a family is below `re-gen`, so a new register is in no family (`NoFam.of_ge`);
* `FamHome.frame`: (FAM-HOME) and the frame of the families across a step that keeps the open calls and the
  open code of the blocks of their bonds, where a register that a block names is one that the block named
  before or is in no family, and a new proxy and what it stands for are in no family;
* `FamHome.prep`: the same for ops put in front of blocks that are no blocks of bonds (the shape `hunp` of the
  laws: `Prep K`);
* `FamHome.emit`: the same for `+emit` of a block.

`FamHome.hop`, `FamHome.prep1` (thirty-eighth run): a new block that names no register, ops in front of one
block.  What these do not cover: a gate that records a request or puts ops in front of the block
of a bond, the birth of a call, and the cut of `+meet-lax` (which moves the code of a block to a new one).
-/

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.Raw.SectCountCheck
open Formalization.Compiler (TreapMap)
open Lazy

/-- What an op brings into a family is among the registers that it names. -/
theorem famOp_sub {p : Pole} {x : Nat} (h : x ∈ famOp p) : x ∈ Opt.poleRegs p := by
  cases p <;> simp [famOp, Opt.aliasDst, Opt.poleRegs] at h ⊢ <;>
    first | exact h | omega | (rcases h with h | h | h <;> simp [h]) | (rcases h with h | h <;> simp [h]) | simp [h]

/-- **A register of a family is below `re-gen`.** -/
theorem Fam.lt {s : GenSf TM} (h : StOK s) {o : Nat} {c : SoftCall} (hc : HoonMap.get s.soft o = some c)
    {x : Nat} (hf : Fam s o c x) : x < s.g.re := by
  rcases hf with hf | ⟨q, hq, hf⟩ | ⟨b, hb, hf⟩
  · exact h.ned_lt o c hc x hf
  · exact (h.soft.req o c hc q hq).2 x hf
  · rw [get_unpM] at hb
    cases hb0 : HoonMap.get s.g.blocks o with
    | none => rw [hb0] at hb; cases hb
    | some b0 =>
      rw [hb0] at hb
      simp only [Option.map_some, Option.some.injEq] at hb
      subst hb
      obtain ⟨p, hp, hx⟩ := List.mem_flatMap.1 hf
      obtain ⟨p0, hp0, rfl⟩ := List.mem_map.1 hp
      have hx' := famOp_sub hx
      rw [poleRegs_renPole] at hx'
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx'
      exact unproxy_lt h (h.uses o b0 hb0 y (List.mem_append_left _ (List.mem_flatMap.2 ⟨p0, hp0, hy⟩)))

/-- The register is in no family. -/
def NoFam (s : GenSf TM) (x : Nat) : Prop := ∀ o c, HoonMap.get s.soft o = some c → ¬ Fam s o c x

/-- A new register is in no family. -/
theorem NoFam.of_ge {s : GenSf TM} (h : StOK s) {x : Nat} (hx : s.g.re ≤ x) : NoFam s x :=
  fun o c hc hf => by have := Fam.lt h hc hf; omega

/-- A register in no family stays in none across a step that makes no family grow. -/
theorem FamKeep.noFam {sa sb : GenSf TM} (h : FamKeep sa sb) {x : Nat} (n : NoFam sa x) : NoFam sb x :=
  fun o c' hc hf => by
    obtain ⟨c, hc0, hf0⟩ := h o c' x hc hf
    exact n o c hc0 hf0

/-- A block register of a goal's need is in no family ((GOAL-FREE) read at one register). -/
theorem GFree.noFam {s : GenSf TM} {laz : Lazy LS} (h : GFree s laz) {x : Nat} (hx : BlkReg s laz x) :
    NoFam s x := h x hx

/-- An op of a list without its last op, with ops put in front: one of the ops in front, or an op of the
list without its last op. -/
theorem mem_dropLast_append {α : Type} {K l : List α} {p : α} (h : p ∈ (K ++ l).dropLast) :
    p ∈ K ∨ p ∈ l.dropLast := by
  cases l with
  | nil => rw [List.append_nil] at h; exact Or.inl (List.dropLast_subset _ h)
  | cons a l =>
    rw [List.dropLast_append_of_ne_nil (List.cons_ne_nil _ _)] at h
    exact List.mem_append.1 h

/-- **(FAM-HOME) across a step that opens no call, records nothing and leaves the blocks of the bonds**: a
register that a block names behind the step is one that the block named before, or is in no family; the same of
the registers of its ops but the last and of its terminator (what (HOME) asks of an epilogue); a new proxy and the register that it stands for are in no family. -/
theorem FamHome.frame {sa sb : GenSf TM} (h : FamHome sa) (hok : StOK sa) (hso : sb.soft = sa.soft)
    (hbond : ∀ o c, HoonMap.get sa.soft o = some c → HoonMap.get (unpM sb.g) o = HoonMap.get (unpM sa.g) o)
    (hreg : ∀ y b', HoonMap.get (unpM sb.g) y = some b' →
      ∀ x ∈ b'.body.flatMap Opt.poleRegs ++ Opt.finRegs b'.fin, NoFam sa x ∨
        ∃ b, HoonMap.get (unpM sa.g) y = some b ∧ x ∈ b.body.flatMap Opt.poleRegs ++ Opt.finRegs b.fin)
    (hfin : ∀ y b', HoonMap.get (unpM sb.g) y = some b' →
      ∀ x ∈ b'.body.dropLast.flatMap Opt.poleRegs ++ Opt.finRegs b'.fin, NoFam sa x ∨
        ∃ b, HoonMap.get (unpM sa.g) y = some b ∧ x ∈ b.body.dropLast.flatMap Opt.poleRegs ++ Opt.finRegs b.fin)
    (hcond : ∀ k e, HoonMap.get sb.g.cond k = some e →
      HoonMap.get sa.g.cond k = some e ∨ (NoFam sa k ∧ NoFam sa e.1))
    (hun : ∀ r, r < sa.g.re → unproxy sb.g.cond r = unproxy sa.g.cond r) :
    FamHome sb ∧ FamFr sa sb := by
  refine ⟨fun o c hc x hf => ?_, FamFr.same hso hbond⟩
  rw [hso] at hc
  have hf0 : Fam sa o c x := by
    unfold Fam at hf ⊢
    rw [hbond o c hc] at hf
    exact hf
  have H := h o c hc x hf0
  have nf : ¬ NoFam sa x := fun n => n o c hc hf0
  refine ⟨fun y b' hb' hhome hx => ?_, fun ep body b' hk ha hb' hx => ?_, fun y e' he' q hq => ?_,
    fun y e' he' hne => ?_, fun y e' he' hk => ?_, ?_, fun k e hk => ?_, fun y e' he' hne => ?_⟩
  · rcases hreg y b' hb' x hx with h1 | ⟨b, hb, hxb⟩
    · exact nf h1
    · exact H.blk y b hb hhome hxb
  · rcases hfin ep b' hb' x hx with h1 | ⟨b, hb, hxb⟩
    · exact nf h1
    · exact H.epi ep body b hk ha hb hxb
  · rw [hso] at he'
    rw [hun q.1 (hok.soft.req y e' he' q hq).1]
    exact H.src y e' he' q hq
  · rw [hso] at he'; exact H.ned y e' he' hne
  · rw [hso] at he'; exact H.pro y e' he' hk
  · cases hk : HoonMap.get sb.g.cond x with
    | none => rfl
    | some e =>
      rcases hcond x e hk with h1 | ⟨h1, _⟩
      · rw [H.nprox] at h1; cases h1
      · exact absurd h1 nf
  · rcases hcond k e hk with h1 | ⟨_, h2⟩
    · exact H.ndef k e h1
    · exact fun e' => nf (e' ▸ h2)
  · rw [hso] at he'; exact H.oth y e' he' hne

/-- **(FAM-HOME) across ops put in front of blocks that are no blocks of bonds** (`K`, as the open code reads
them), when the ops name registers that are in no family and the proxies are the same. -/
theorem FamHome.prep {sa sb : GenSf TM} (h : FamHome sa) (hok : StOK sa) (hso : sb.soft = sa.soft)
    (hcond : sb.g.cond = sa.g.cond) {K : Nat → List Pole}
    (hunp : ∀ y, HoonMap.get (unpM sb.g) y =
      (HoonMap.get (unpM sa.g) y).map fun b => ⟨b.par, K y ++ b.body, b.fin⟩)
    (hK : ∀ y, ∀ p ∈ K y, ∀ x ∈ Opt.poleRegs p, NoFam sa x)
    (hKb : ∀ o c, HoonMap.get sa.soft o = some c → K o = []) : FamHome sb ∧ FamFr sa sb := by
  have old : ∀ y b', HoonMap.get (unpM sb.g) y = some b' →
      ∃ b, HoonMap.get (unpM sa.g) y = some b ∧ b' = ⟨b.par, K y ++ b.body, b.fin⟩ := by
    intro y b' hb'
    rw [hunp] at hb'
    cases hb : HoonMap.get (unpM sa.g) y with
    | none => rw [hb] at hb'; cases hb'
    | some b => rw [hb] at hb'; exact ⟨b, rfl, (Option.some.inj hb').symm⟩
  refine h.frame hok hso (fun o c hc => ?_) (fun y b' hb' x hx => ?_) (fun y b' hb' x hx => ?_)
    (fun k e hk => Or.inl (by rw [← hcond]; exact hk)) (fun r _ => by rw [hcond])
  · rw [hunp, hKb o c hc]
    cases HoonMap.get (unpM sa.g) o <;> rfl
  · obtain ⟨b, hb, rfl⟩ := old y b' hb'
    rcases List.mem_append.1 hx with hx | hx
    · rw [List.flatMap_append] at hx
      rcases List.mem_append.1 hx with hx | hx
      · obtain ⟨p, hp, hxp⟩ := List.mem_flatMap.1 hx
        exact Or.inl (hK y p hp x hxp)
      · exact Or.inr ⟨b, hb, List.mem_append_left _ hx⟩
    · exact Or.inr ⟨b, hb, List.mem_append_right _ hx⟩
  · obtain ⟨b, hb, rfl⟩ := old y b' hb'
    rcases List.mem_append.1 hx with hx | hx
    · obtain ⟨p, hp, hxp⟩ := List.mem_flatMap.1 hx
      rcases mem_dropLast_append hp with hp | hp
      · exact Or.inl (hK y p hp x hxp)
      · exact Or.inr ⟨b, hb, List.mem_append_left _ (List.mem_flatMap.2 ⟨p, hp, hxp⟩)⟩
    · exact Or.inr ⟨b, hb, List.mem_append_right _ hx⟩

/-- **(FAM-HOME) across `+emit`** of a block whose registers, as the open code reads them, are in no family. -/
theorem FamHome.emit {s : GenSf TM} (h : FamHome s) (hok : StOK s) (b : Blob)
    (hb : ∀ x ∈ (renBlob (unproxy s.g.cond) b).body.flatMap Opt.poleRegs ++
      Opt.finRegs (renBlob (unproxy s.g.cond) b).fin, NoFam s x) :
    FamHome (emitS s b) ∧ FamFr s (emitS s b) := by
  have hne : ∀ o c, HoonMap.get s.soft o = some c → o ≠ s.g.bo := fun o c hc e => by
    have := hok.key_lt hc; omega
  refine h.frame hok rfl (fun o c hc => ?_) (fun y b' hb' x hx => ?_) (fun y b' hb' x hx => ?_)
    (fun k e hk => Or.inl hk) (fun r _ => rfl)
  · rw [get_unpM_emitS, if_neg (hne o c hc)]
  · rw [get_unpM_emitS] at hb'
    by_cases hy : y = s.g.bo
    · rw [if_pos hy] at hb'; cases hb'
      exact Or.inl (hb x hx)
    · rw [if_neg hy] at hb'; exact Or.inr ⟨b', hb', hx⟩
  · rw [get_unpM_emitS] at hb'
    by_cases hy : y = s.g.bo
    · rw [if_pos hy] at hb'; cases hb'
      rcases List.mem_append.1 hx with hx | hx
      · obtain ⟨p, hp, hxp⟩ := List.mem_flatMap.1 hx
        exact Or.inl (hb x (List.mem_append_left _ (List.mem_flatMap.2 ⟨p, List.dropLast_subset _ hp, hxp⟩)))
      · exact Or.inl (hb x (List.mem_append_right _ hx))
    · rw [if_neg hy] at hb'; exact Or.inr ⟨b', hb', hx⟩

/-- A register below `re-gen` that is in no family stays in none across a frame of the families. -/
theorem FamFr.noFam {sa sb : GenSf TM} (h : FamFr sa sb) {x : Nat} (n : NoFam sa x) (hx : x < sa.g.re) :
    NoFam sb x := fun o c' hc' hf => by
  obtain ⟨c, hc, hf0⟩ := h.old o c' x hc' hf hx
  exact n o c hc hf0

/-- **(FAM-HOME) across a new block that names no register** (the hop block of `+lerf`), in a state with the
same calls and proxies (thirty-eighth run). -/
theorem FamHome.hop {sa sb : GenSf TM} (h : FamHome sa) (hok : StOK sa) (hso : sb.soft = sa.soft)
    (hcond : sb.g.cond = sa.g.cond) {b0 : Blob}
    (hU : ∀ x, HoonMap.get (unpM sb.g) x = if x = sa.g.bo then some b0 else HoonMap.get (unpM sa.g) x)
    (hb0 : ∀ x, x ∉ b0.body.flatMap Opt.poleRegs ++ Opt.finRegs b0.fin) :
    FamHome sb ∧ FamFr sa sb ∧ FamKeep sa sb := by
  have hbond : ∀ o c, HoonMap.get sa.soft o = some c →
      HoonMap.get (unpM sb.g) o = HoonMap.get (unpM sa.g) o := fun o c hc => by
    rw [hU, if_neg (Nat.ne_of_lt (hok.key_lt hc))]
  refine (fun (k : FamHome sb ∧ FamFr sa sb) => ⟨k.1, k.2, FamKeep.same hso hbond⟩) ?_
  refine h.frame hok hso hbond (fun y b' hb' x hx => ?_) (fun y b' hb' x hx => ?_)
    (fun k e hk => Or.inl (by rw [← hcond]; exact hk)) (fun r _ => by rw [hcond])
  · rw [hU] at hb'
    by_cases hy : y = sa.g.bo
    · rw [if_pos hy] at hb'; cases hb'
      exact absurd hx (hb0 x)
    · rw [if_neg hy] at hb'; exact Or.inr ⟨b', hb', hx⟩
  · rw [hU] at hb'
    by_cases hy : y = sa.g.bo
    · rw [if_pos hy] at hb'; cases hb'
      refine absurd ?_ (hb0 x)
      rcases List.mem_append.1 hx with hx | hx
      · obtain ⟨p, hp, hxp⟩ := List.mem_flatMap.1 hx
        exact List.mem_append_left _ (List.mem_flatMap.2 ⟨p, List.dropLast_subset _ hp, hxp⟩)
      · exact List.mem_append_right _ hx
    · rw [if_neg hy] at hb'; exact Or.inr ⟨b', hb', hx⟩

/-- **(FAM-HOME) across ops put in front of ONE block that is the block of no bond**, when the ops name registers
that are in no family and the proxies are the same (thirty-eighth run; `FamHome.prep` at one block). -/
theorem FamHome.prep1 {sa sb : GenSf TM} (h : FamHome sa) (hok : StOK sa) (hok' : StOK sb)
    (hso : sb.soft = sa.soft) (hcond : sb.g.cond = sa.g.cond) (hbo : sb.g.bo = sa.g.bo) {o : Nat} {K : List Pole}
    {b0 : Blob} (ho : HoonMap.get sa.soft o = none) (hb : HoonMap.get (unpM sa.g) o = some b0)
    (hat : HoonMap.get (unpM sb.g) o = some ⟨b0.par, K ++ b0.body, b0.fin⟩)
    (hfr : ∀ y, y ≠ o → y < sa.g.bo → HoonMap.get (unpM sb.g) y = HoonMap.get (unpM sa.g) y)
    (hK : ∀ p ∈ K, ∀ x ∈ Opt.poleRegs p, NoFam sa x) : FamHome sb ∧ FamFr sa sb ∧ FamKeep sa sb := by
  have hnone : ∀ t : GenSf TM, StOK t → ∀ y, t.g.bo ≤ y → HoonMap.get (unpM t.g) y = none := by
    intro t ht y hy
    rw [get_unpM]
    cases hb : HoonMap.get t.g.blocks y with
    | none => rfl
    | some b => have := (ht.lab y b hb).1; omega
  have hunp : ∀ y, HoonMap.get (unpM sb.g) y =
      (HoonMap.get (unpM sa.g) y).map fun b => ⟨b.par, (if y = o then K else []) ++ b.body, b.fin⟩ := by
    intro y
    by_cases hy : y = o
    · rw [hy, hat, hb, if_pos rfl]; rfl
    · rw [if_neg hy]
      by_cases hlt : y < sa.g.bo
      · rw [hfr y hy hlt]
        cases HoonMap.get (unpM sa.g) y <;> rfl
      · rw [hnone sa hok y (Nat.le_of_not_lt hlt), hnone sb hok' y (by rw [hbo]; exact Nat.le_of_not_lt hlt)]
        rfl
  have hKb : ∀ o' c, HoonMap.get sa.soft o' = some c → (if o' = o then K else []) = [] := fun o' c hc => by
    rw [if_neg (fun e => by rw [e, ho] at hc; cases hc)]
  obtain ⟨a, b⟩ := h.prep hok hso hcond (K := fun y => if y = o then K else []) hunp
    (fun y p hp x hx => by
      by_cases hy : y = o
      · rw [if_pos hy] at hp; exact hK p hp x hx
      · rw [if_neg hy] at hp; cases hp) hKb
  refine ⟨a, b, FamKeep.same hso (fun o' c hc => ?_)⟩
  rw [hunp, hKb o' c hc]
  cases HoonMap.get (unpM sa.g) o' <;> rfl

end Formalization.SkaModel.RunSpec
