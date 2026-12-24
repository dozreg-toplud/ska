import lemmas.RunS.RunFamDef
import lemmas.RunS.RunPrep

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]
variable {blQ : Type} {blT : Formalization.SkaModel.Frame → blQ} {blO : Formalization.SkaModel.Frame → Formalization.SkaModel.Frame} {blG : Formalization.SkaModel.Trace → Prop} [Formalization.SkaModel.RunSpec.BlurAt blT blO blG]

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
    (hun : ∀ r, r < sa.g.re → unproxy sb.g.cond r = unproxy sa.g.cond r)
    (hpar : ∀ y b', HoonMap.get (unpM sb.g) y = some b' → ∀ x ∈ b'.par, NoFam sa x ∨
      ∃ b, HoonMap.get (unpM sa.g) y = some b ∧ x ∈ b.par) :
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
    fun y e' he' hne => ?_, fun y e' he' hk => ?_, ?_, fun k e hk => ?_, fun y e' he' hne => ?_,
    fun y b' hb' hx => ?_⟩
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
  · rcases hpar y b' hb' x hx with h1 | ⟨b, hb, hxb⟩
    · exact nf h1
    · exact H.par y b hb hxb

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
    (fun y b' hb' x hx => by obtain ⟨b, hb, rfl⟩ := old y b' hb'; exact Or.inr ⟨b, hb, hx⟩)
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
      Opt.finRegs (renBlob (unproxy s.g.cond) b).fin, NoFam s x)
    (hp : ∀ x ∈ (renBlob (unproxy s.g.cond) b).par, NoFam s x := by intro x hx; first | cases hx | simp at hx) :
    FamHome (emitS s b) ∧ FamFr s (emitS s b) := by
  have hne : ∀ o c, HoonMap.get s.soft o = some c → o ≠ s.g.bo := fun o c hc e => by
    have := hok.key_lt hc; omega
  refine h.frame hok rfl (fun o c hc => ?_) (fun y b' hb' x hx => ?_) (fun y b' hb' x hx => ?_)
    (fun k e hk => Or.inl hk) (fun r _ => rfl) (fun y b' hb' x hx => by
      rw [get_unpM_emitS] at hb'
      by_cases hy : y = s.g.bo
      · rw [if_pos hy] at hb'; cases hb'
        exact Or.inl (hp x hx)
      · rw [if_neg hy] at hb'; exact Or.inr ⟨b', hb', hx⟩)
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
    (hb0 : ∀ x, x ∉ b0.body.flatMap Opt.poleRegs ++ Opt.finRegs b0.fin)
    (hp0 : b0.par = [] := by rfl) :
    FamHome sb ∧ FamFr sa sb ∧ FamKeep sa sb := by
  have hbond : ∀ o c, HoonMap.get sa.soft o = some c →
      HoonMap.get (unpM sb.g) o = HoonMap.get (unpM sa.g) o := fun o c hc => by
    rw [hU, if_neg (Nat.ne_of_lt (hok.key_lt hc))]
  refine (fun (k : FamHome sb ∧ FamFr sa sb) => ⟨k.1, k.2, FamKeep.same hso hbond⟩) ?_
  refine h.frame hok hso hbond (fun y b' hb' x hx => ?_) (fun y b' hb' x hx => ?_)
    (fun k e hk => Or.inl (by rw [← hcond]; exact hk)) (fun r _ => by rw [hcond]) (fun y b' hb' x hx => by
      rw [hU] at hb'
      by_cases hy : y = sa.g.bo
      · rw [if_pos hy] at hb'; cases hb'
        rw [hp0] at hx; cases hx
      · rw [if_neg hy] at hb'; exact Or.inr ⟨b', hb', hx⟩)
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

/-! ## The leaves that the sites of the posts read (thirty-eighth run) -/

/-- A register at or above `re-gen`, as the open code reads it, is in no family. -/
theorem NoFam.unp_ge {s : GenSf TM} (h : StOK s) {x : Nat} (hx : s.g.re ≤ x) : NoFam s (unproxy s.g.cond x) := by
  have e : unproxy s.g.cond x = x := by
    unfold unproxy
    cases hc : HoonMap.get s.g.cond x with
    | none => rfl
    | some v => have := (h.cond x v hc).1; omega
  rw [e]; exact NoFam.of_ge h hx

theorem Fam.sameU {sa sb : GenSf TM} (hU : ∀ x, HoonMap.get (unpM sb.g) x = HoonMap.get (unpM sa.g) x) {o : Nat}
    {c : SoftCall} {x : Nat} : Fam sb o c x ↔ Fam sa o c x := by
  unfold Fam; rw [hU]

theorem Home.sameU {sa sb : GenSf TM} (hso : sb.soft = sa.soft)
    (hU : ∀ x, HoonMap.get (unpM sb.g) x = HoonMap.get (unpM sa.g) x) (hcond : sb.g.cond = sa.g.cond) {o : Nat}
    {c : SoftCall} {x : Nat} (h : Home sa o c x) : Home sb o c x :=
  ⟨fun y b hb => h.blk y b (by rw [← hU]; exact hb),
   fun ep body b hk ha hb => h.epi ep body b hk ha (by rw [← hU]; exact hb),
   fun y e' he q hq => by rw [hcond]; exact h.src y e' (by rw [← hso]; exact he) q hq,
   fun y e' he => h.ned y e' (by rw [← hso]; exact he),
   fun y e' he => h.pro y e' (by rw [← hso]; exact he),
   by rw [hcond]; exact h.nprox,
   fun k c' hk => h.ndef k c' (by rw [← hcond]; exact hk),
   fun y e' he => h.oth y e' (by rw [← hso]; exact he),
   fun y b hb => h.par y b (by rw [← hU]; exact hb)⟩

/-- **A state with the same open code, calls, soft labels and proxies**: the families and what they say of a
need are the same (no premise on the state). -/
theorem FamG.sameS {sa sb : GenSf TM} {laz : Lazy LS} (hso : sb.soft = sa.soft) (hsp : sb.sofp = sa.sofp)
    (hU : ∀ x, HoonMap.get (unpM sb.g) x = HoonMap.get (unpM sa.g) x) (hcond : sb.g.cond = sa.g.cond)
    (h : FamG sa laz) : FamG sb laz ∧ FamFr sa sb :=
  ⟨⟨fun o c hc x hf => Home.sameU hso hU hcond (h.1 o c (by rw [← hso]; exact hc) x ((Fam.sameU hU).1 hf)),
    fun x hx o c hc hf => h.2.1 x (hx.imp id (fun ⟨e, he, hp, hy⟩ => ⟨e, he, by rw [← hsp]; exact hp, hy⟩)) o c
      (by rw [← hso]; exact hc) ((Fam.sameU hU).1 hf),
    fun e he p hp r hr => by
      obtain ⟨c, hc, hf⟩ := h.2.2 e he p (by rw [← hsp]; exact hp) r hr
      exact ⟨c, by rw [hso]; exact hc, (Fam.sameU hU).2 hf⟩⟩,
   FamFr.same hso (fun o _ _ => hU o)⟩

/-- **A state with the same open code, calls and proxies has the same families.** -/
theorem FamHome.sameU {sa sb : GenSf TM} (h : FamHome sa) (hok : StOK sa) (hso : sb.soft = sa.soft)
    (hU : ∀ x, HoonMap.get (unpM sb.g) x = HoonMap.get (unpM sa.g) x) (hcond : sb.g.cond = sa.g.cond) :
    FamHome sb ∧ FamFr sa sb ∧ FamKeep sa sb := by
  obtain ⟨a, b⟩ := h.frame hok hso (fun o _ _ => hU o) (fun y b' hb' x hx => Or.inr ⟨b', by rw [← hU]; exact hb', hx⟩)
    (fun y b' hb' x hx => Or.inr ⟨b', by rw [← hU]; exact hb', hx⟩)
    (fun k e hk => Or.inl (by rw [← hcond]; exact hk)) (fun r _ => by rw [hcond])
    (fun y b' hb' x hx => Or.inr ⟨b', by rw [← hU]; exact hb', hx⟩)
  exact ⟨a, b, FamKeep.same hso (fun o _ _ => hU o)⟩

/-- **(FAM-HOME) across `+emit` of a block whose registers, as WRITTEN, are new of an earlier state `sa` with the
same open code, calls and proxies, or in no family as the open code reads them**: the commonest leaf of a case
(registers by `+re`, then one block). -/
theorem FamHome.emitRe {sa s : GenSf TM} (h : FamHome sa) (hok : StOK sa) (hoks : StOK s) (hso : s.soft = sa.soft)
    (hU : ∀ x, HoonMap.get (unpM s.g) x = HoonMap.get (unpM sa.g) x) (hcond : s.g.cond = sa.g.cond)
    (hre : sa.g.re ≤ s.g.re) (b : Blob)
    (hb : ∀ x ∈ b.body.flatMap Opt.poleRegs ++ Opt.finRegs b.fin,
      sa.g.re ≤ x ∨ NoFam sa (unproxy sa.g.cond x))
    (hp : ∀ x ∈ b.par, sa.g.re ≤ x ∨ NoFam sa (unproxy sa.g.cond x) := by intro x hx; first | cases hx | simp at hx) :
    FamHome (emitS s b) ∧ FamFr sa (emitS s b) ∧ FamKeep sa (emitS s b) := by
  obtain ⟨h1, f1, k1⟩ := h.sameU hok hso hU hcond
  have hne : ∀ o c, HoonMap.get s.soft o = some c → o ≠ s.g.bo := fun o c hc e => by
    have := hoks.key_lt hc; omega
  have hreg : ∀ x ∈ (renBlob (unproxy s.g.cond) b).body.flatMap Opt.poleRegs ++
      Opt.finRegs (renBlob (unproxy s.g.cond) b).fin, NoFam s x := by
    intro x hx
    have hx' : ∃ y ∈ b.body.flatMap Opt.poleRegs ++ Opt.finRegs b.fin, x = unproxy s.g.cond y := by
      rcases List.mem_append.1 hx with hx | hx
      · obtain ⟨p, hp, hxp⟩ := List.mem_flatMap.1 hx
        obtain ⟨p0, hp0, rfl⟩ := List.mem_map.1 hp
        rw [poleRegs_renPole] at hxp
        obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hxp
        exact ⟨y, List.mem_append_left _ (List.mem_flatMap.2 ⟨p0, hp0, hy⟩), rfl⟩
      · have hx2 : x ∈ Opt.finRegs (renFin (unproxy s.g.cond) b.fin) := hx
        rw [finRegs_renFin] at hx2
        obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx2
        exact ⟨y, List.mem_append_right _ hy, rfl⟩
    obtain ⟨y, hy, rfl⟩ := hx'
    rw [hcond]
    rcases hb y hy with hge | hn
    · exact k1.noFam (NoFam.unp_ge hok hge)
    · exact k1.noFam hn
  have hpr : ∀ x ∈ (renBlob (unproxy s.g.cond) b).par, NoFam s x := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 (show x ∈ b.par.map (unproxy s.g.cond) from hx)
    rw [hcond]
    rcases hp y hy with hge | hn
    · exact k1.noFam (NoFam.unp_ge hok hge)
    · exact k1.noFam hn
  obtain ⟨h2, f2⟩ := h1.emit hoks b hreg hpr
  exact ⟨h2, f1.trans f2 hre, k1.trans (FamKeep.same rfl (fun o c hc => by
    rw [get_unpM_emitS, if_neg (hne o c hc)]))⟩

/-- (GOAL-FREE) and (PEND-FAM) of a need without entries whose registers are in no family. -/
theorem FamG.ofSureFree {s : GenSf TM} {sur : Sure LS} (h : FamHome s)
    (hf : ∀ x ∈ flattenNeed sur.ned, NoFam s x) : FamG s (ofSure sur) :=
  ⟨h, fun x hx => hx.elim (hf x) (fun ⟨_, he, _⟩ => (by cases he)), fun _ he => (by cases he)⟩

/-- **`+emit` of a block that names no register, toward the empty need** (`+bomb`). -/
theorem FamHome.emitBunt {s : GenSf TM} (h : FamHome s) (hok : StOK s) (b : Blob)
    (hb : ∀ x, x ∉ b.body.flatMap Opt.poleRegs ++ Opt.finRegs b.fin)
    (hp : ∀ x ∈ b.par, s.g.re ≤ x ∨ NoFam s (unproxy s.g.cond x) := by intro x hx; first | cases hx | simp at hx) :
    FamG (emitS s b) (ofSure Sure.bunt) ∧ FamFr s (emitS s b) := by
  obtain ⟨a1, a2, _⟩ := h.emitRe hok hok rfl (fun _ => rfl) rfl (Nat.le_refl _) b (fun x hx => absurd hx (hb x)) hp
  exact ⟨FamG.ofSureFree a1 (fun x hx => by cases hx), a2⟩

/-- (GOAL-FREE) of a need whose registers are all in no family. -/
theorem GFree.ofLazyFree {s : GenSf TM} {laz : Lazy LS} (hf : ∀ x ∈ lazyRegs laz, NoFam s x) : GFree s laz :=
  fun x hx => hf x (mem_lazyRegs.2 (hx.imp id (fun ⟨e, he, _, hy⟩ => ⟨⟨e.o, e.sure, A 0, whole⟩,
    List.mem_map.2 ⟨e, he, rfl⟩, hy⟩)))

/-! ## The walk of a gate at blocks, from the gate's leaf (`GateFam`) -/

theorem RegOK.next {s : GenSf TM} {g' : Gen TM} (G : GateFam s g') {y : Nat} (h : RegOK s y) :
    RegOK ⟨g', s.soft, s.sofp⟩ y :=
  ⟨Nat.lt_of_lt_of_le h.1 G.re_le, by rw [G.cond_old y h.1]; exact h.2.1, G.keep.noFam h.2.2⟩

theorem GateFam.refl {s : GenSf TM} (hok : StOK s) (h : FamHome s) : GateFam s s.g :=
  ⟨hok, h, FamFr.refl s, FamKeep.refl s, Nat.le_refl _, Nat.le_refl _, fun _ _ => rfl⟩

theorem GateFam.trans {s : GenSf TM} {g1 g2 : Gen TM} (G1 : GateFam s g1) (G2 : GateFam ⟨g1, s.soft, s.sofp⟩ g2) :
    GateFam s g2 :=
  ⟨G2.ok, G2.home, G1.fr.trans G2.fr G1.re_le, G1.keep.trans G2.keep, Nat.le_trans G1.re_le G2.re_le,
    Nat.le_trans G1.bo_le G2.bo_le, fun k hk => by
      rw [G2.cond_old k (Nat.lt_of_lt_of_le hk G1.re_le), G1.cond_old k hk]⟩

theorem EntPre.next {s : GenSf TM} {g' : Gen TM} (G : GateFam s g') {o : Nat} {sur : Sure LS}
    (h : EntPre s o sur) : EntPre ⟨g', s.soft, s.sofp⟩ o sur :=
  ⟨Nat.lt_of_lt_of_le h.1 G.bo_le, h.2.1, fun y hy => (h.2.2.1 y hy).next G, h.2.2.2⟩

/-- **The walk of a gate over entries at blocks that are home blocks of no open call**, from the leaf of the
gate: `R` are the registers that the gate reads besides the entry's need. -/
theorem GateFam.walk {f : Nat → Sure LS → CM TM Unit} {R : Nat → Prop} (hf : GateLeaf f R) :
    ∀ (ents : List (LazyEnt LS)) (s : GenSf TM) (g' : Gen TM), StOK s → FamHome s →
      walkEnts f ents s.g = some ((), g') → (∀ y, R y → RegOK s y) →
      (∀ e ∈ ents, EntPre s e.o e.sure) → GateFam s g'
  | [], s, g', hok, h, hw, _, _ => by
    have hw' : some ((), s.g) = some ((), g') := hw
    cases hw'
    exact GateFam.refl hok h
  | e :: rest, s, g', hok, h, hw, hR, hE => by
    have hw' : (f e.o e.sure s.g).bind (fun p => walkEnts f rest p.2) = some ((), g') := hw
    cases h1 : f e.o e.sure s.g with
    | none => rw [h1] at hw'; cases hw'
    | some p =>
      obtain ⟨u, g1⟩ := p
      rw [h1] at hw'
      have hw2 : walkEnts f rest g1 = some ((), g') := hw'
      have G1 : GateFam s g1 := hf e.o e.sure s g1 h1 hok h (hE e (List.mem_cons_self ..)) hR
      have G2 := GateFam.walk hf rest ⟨g1, s.soft, s.sofp⟩ g' G1.ok G1.home hw2 (fun y hy => (hR y hy).next G1)
        (fun e' he' => (hE e' (List.mem_cons_of_mem _ he')).next G1)
      exact G1.trans G2

/-- **`+walk-lazy` of a gate at blocks**: the gate at the block `o` with the sure part, then the entries. -/
theorem GateFam.lazy {f : Nat → Sure LS → CM TM Unit} {R : Nat → Prop} (hf : GateLeaf f R) {o : Nat}
    {laz : Lazy LS} {s : GenSf TM} {g' : Gen TM} (hok : StOK s) (h : FamHome s)
    (hw : walkLazy f o laz s.g = some ((), g')) (hR : ∀ y, R y → RegOK s y)
    (ho : EntPre s o laz.sure) (hE : ∀ e ∈ laz.ents, EntPre s e.o e.sure) : GateFam s g' :=
  GateFam.walk hf (⟨o, default, laz.sure⟩ :: laz.ents) s g' hok h hw hR (fun e he => by
    rcases List.mem_cons.1 he with rfl | he
    · exact ho
    · exact hE e he)

/-- **`+emit` as a gate's step**: a block whose registers, as written, are new or in no family. -/
theorem GateFam.emit {s : GenSf TM} (h : FamHome s) (hok : StOK s) (b : Blob) (hok' : StOK (emitS s b))
    (hb : ∀ x ∈ b.body.flatMap Opt.poleRegs ++ Opt.finRegs b.fin, s.g.re ≤ x ∨ NoFam s (unproxy s.g.cond x))
    (hp : ∀ x ∈ b.par, s.g.re ≤ x ∨ NoFam s (unproxy s.g.cond x) := by intro x hx; first | cases hx | simp at hx) :
    GateFam s (emitS s b).g := by
  obtain ⟨a1, a2, a3⟩ := h.emitRe hok hok rfl (fun _ => rfl) rfl (Nat.le_refl _) b hb hp
  exact ⟨hok', a1, a2, a3, Nat.le_refl _, Nat.le_succ _, fun _ _ => rfl⟩

/-- A label that belongs to no call and is no block of a bond is a home block of no open call. -/
theorem Own.noHome {s : GenSf TM} {y : Nat} (h : Own s y) (hn : HoonMap.get s.soft y = none) :
    ∀ o c, HoonMap.get s.soft o = some c → ¬ HomeB o c y := fun o c hc hh => by
  rcases hh with e | e | ⟨hk, body, ha⟩ | e
  · rw [e, hc] at hn; cases hn
  · exact (h o c hc).2.1 e
  · exact (h o c hc).2.2 y body hk ha rfl
  · exact (h o c hc).1 e

theorem nodup_of_flatMap {α : Type} (f : α → List Nat) : ∀ (L : List α), (L.flatMap f).Nodup →
    ∀ a ∈ L, (f a).Nodup
  | [], _, a, ha => by cases ha
  | b :: L, h, a, ha => by
    rw [List.flatMap_cons] at h
    have h' := List.nodup_append.1 h
    rcases List.mem_cons.1 ha with rfl | ha
    · exact h'.1
    · exact nodup_of_flatMap f L h'.2.1 a ha

theorem lazyRegs_nodup_sure {laz : Lazy LS} (h : (lazyRegs laz).Nodup) : (flattenNeed laz.sure.ned).Nodup :=
  nodup_of_flatMap (fun q : Req => flattenNeed q.sur.ned) _ h ⟨0, laz.sure, A 0, whole⟩ (List.mem_cons_self ..)

theorem lazyRegs_nodup_ent {laz : Lazy LS} (h : (lazyRegs laz).Nodup) {e : LazyEnt LS} (he : e ∈ laz.ents) :
    (flattenNeed e.sure.ned).Nodup :=
  nodup_of_flatMap (fun q : Req => flattenNeed q.sur.ned) _ h ⟨e.o, e.sure, A 0, whole⟩
    (List.mem_cons_of_mem _ (List.mem_map.2 ⟨e, he, rfl⟩))

/-- No block of the open code is at or above `bo-gen`. -/
theorem StOK.unpM_none {t : GenSf TM} (ht : StOK t) {y : Nat} (hy : t.g.bo ≤ y) :
    HoonMap.get (unpM t.g) y = none := by
  rw [get_unpM]
  cases hb : HoonMap.get t.g.blocks y with
  | none => rfl
  | some b => have := (ht.lab y b hb).1; omega

/-- **(FAM-HOME) across new blocks whose registers, as the open code reads them, are in no family**, in a state
with the same calls and proxies, the old blocks as they were. -/
theorem FamHome.newBlocks {sa sb : GenSf TM} (h : FamHome sa) (hok : StOK sa) (hso : sb.soft = sa.soft)
    (hcond : sb.g.cond = sa.g.cond)
    (hold : ∀ x, x < sa.g.bo → HoonMap.get (unpM sb.g) x = HoonMap.get (unpM sa.g) x)
    (hnew : ∀ x b, sa.g.bo ≤ x → HoonMap.get (unpM sb.g) x = some b →
      ∀ y ∈ b.body.flatMap Opt.poleRegs ++ Opt.finRegs b.fin, NoFam sa y)
    (hnp : ∀ x b, sa.g.bo ≤ x → HoonMap.get (unpM sb.g) x = some b → ∀ y ∈ b.par, NoFam sa y) :
    FamHome sb ∧ FamFr sa sb ∧ FamKeep sa sb := by
  have hbond : ∀ o c, HoonMap.get sa.soft o = some c →
      HoonMap.get (unpM sb.g) o = HoonMap.get (unpM sa.g) o := fun o c hc => hold o (hok.key_lt hc)
  refine (fun (k : FamHome sb ∧ FamFr sa sb) => ⟨k.1, k.2, FamKeep.same hso hbond⟩) ?_
  refine h.frame hok hso hbond (fun y b' hb' x hx => ?_) (fun y b' hb' x hx => ?_)
    (fun k e hk => Or.inl (by rw [← hcond]; exact hk)) (fun r _ => by rw [hcond]) (fun y b' hb' x hx => by
      by_cases hy : y < sa.g.bo
      · exact Or.inr ⟨b', by rw [← hold y hy]; exact hb', hx⟩
      · exact Or.inl (hnp y b' (Nat.le_of_not_lt hy) hb' x hx))
  · by_cases hy : y < sa.g.bo
    · exact Or.inr ⟨b', by rw [← hold y hy]; exact hb', hx⟩
    · exact Or.inl (hnew y b' (Nat.le_of_not_lt hy) hb' x hx)
  · by_cases hy : y < sa.g.bo
    · exact Or.inr ⟨b', by rw [← hold y hy]; exact hb', hx⟩
    · refine Or.inl (hnew y b' (Nat.le_of_not_lt hy) hb' x ?_)
      rcases List.mem_append.1 hx with hx | hx
      · obtain ⟨p, hp, hxp⟩ := List.mem_flatMap.1 hx
        exact List.mem_append_left _ (List.mem_flatMap.2 ⟨p, List.dropLast_subset _ hp, hxp⟩)
      · exact List.mem_append_right _ hx

/-- **(FAM-HOME) across new blocks that name no register** (hop blocks). -/
theorem FamHome.newBare {sa sb : GenSf TM} (h : FamHome sa) (hok : StOK sa) (hso : sb.soft = sa.soft)
    (hcond : sb.g.cond = sa.g.cond)
    (hold : ∀ x, x < sa.g.bo → HoonMap.get (unpM sb.g) x = HoonMap.get (unpM sa.g) x)
    (hnew : ∀ x b, sa.g.bo ≤ x → HoonMap.get (unpM sb.g) x = some b →
      ∀ y, y ∉ b.body.flatMap Opt.poleRegs ++ Opt.finRegs b.fin)
    (hnp : ∀ x b, sa.g.bo ≤ x → HoonMap.get (unpM sb.g) x = some b → b.par = []) :
    FamHome sb ∧ FamFr sa sb ∧ FamKeep sa sb :=
  h.newBlocks hok hso hcond hold (fun x b hx hb y hy => absurd hy (hnew x b hx hb y))
    (fun x b hx hb y hy => by rw [hnp x b hx hb] at hy; cases hy)

/-- A block register of a need is a register of the need. -/
theorem BlkReg.mem {s : GenSf TM} {laz : Lazy LS} {x : Nat} (h : BlkReg s laz x) : x ∈ lazyRegs laz :=
  mem_lazyRegs.2 (h.imp id (fun ⟨e, he, _, hy⟩ => ⟨⟨e.o, e.sure, A 0, whole⟩, List.mem_map.2 ⟨e, he, rfl⟩, hy⟩))

/-- **A need in flight across a step that keeps the soft labels of its entries**: its registers are old. -/
theorem FamG.fly {sa sb : GenSf TM} {l : Lazy LS} (hF : FamFr sa sb) (hH : FamHome sb)
    (h : GFree sa l ∧ PendFam sa l) (hreg : ∀ x ∈ lazyRegs l, x < sa.g.re)
    (hl : ∀ e ∈ l.ents, HoonMap.get sb.sofp e.o = HoonMap.get sa.sofp e.o) : FamG sb l :=
  FamG.flight hF hH h (fun x hx => ⟨hx.imp id (fun ⟨e, he, hp, hy⟩ => ⟨e, he, by rw [← hl e he]; exact hp, hy⟩),
    hreg x (BlkReg.mem hx)⟩) (fun e he p hp => by rw [← hl e he]; exact hp)

/-- **The need whose sure part became the entry of a block that is no soft label** (`+past`, `+lazy-bound`). -/
theorem FamG.toEntry {s : GenSf TM} {laz : Lazy LS} {o : Nat} {w : LazyWay} (h : FamG s laz)
    (ho : HoonMap.get s.sofp o = none) : FamG s ⟨Sure.bunt, ⟨o, w, laz.sure⟩ :: laz.ents⟩ := by
  refine ⟨h.1, fun x hx => ?_, fun e he p hp x hx => ?_⟩
  · rcases hx with hx | ⟨e, he, hp, hx⟩
    · cases hx
    · rcases List.mem_cons.1 he with rfl | he
      · exact h.2.1 x (Or.inl hx)
      · exact h.2.1 x (Or.inr ⟨e, he, hp, hx⟩)
  · rcases List.mem_cons.1 he with rfl | he
    · have hp' : HoonMap.get s.sofp o = some p := hp
      rw [ho] at hp'; cases hp'
    · exact h.2.2 e he p hp x hx

/-- **The step in front of the two parts of a case, when it is registers by `+re` and one block** whose
registers, as WRITTEN, are new, or are no proxies and registers of the goal's sure need or of no family; the
goals of the two parts are sure needs of such registers (thirty-eighth run). -/
theorem FamX.ofEmit {sa s : GenSf TM} {laz : Lazy LS} {surQ surP : Sure LS} (hok : StOK sa) (hoks : StOK s)
    (hso : s.soft = sa.soft) (hU : ∀ x, HoonMap.get (unpM s.g) x = HoonMap.get (unpM sa.g) x)
    (hcond : s.g.cond = sa.g.cond) (hre : sa.g.re ≤ s.g.re) (b : Blob)
    (hb : ∀ x ∈ b.body.flatMap Opt.poleRegs ++ Opt.finRegs b.fin,
      sa.g.re ≤ x ∨ (HoonMap.get sa.g.cond x = none ∧ (x ∈ flattenNeed laz.sure.ned ∨ NoFam sa x)))
    (hq : ∀ x ∈ flattenNeed surQ.ned, sa.g.re ≤ x ∨ x ∈ flattenNeed laz.sure.ned ∨ NoFam sa x)
    (hp : ∀ x ∈ flattenNeed surP.ned, sa.g.re ≤ x ∨ x ∈ flattenNeed laz.sure.ned ∨ NoFam sa x)
    (hbp : ∀ x ∈ b.par,
      sa.g.re ≤ x ∨ (HoonMap.get sa.g.cond x = none ∧ (x ∈ flattenNeed laz.sure.ned ∨ NoFam sa x)) := by
        intro x hx; first | cases hx | simp at hx) :
    FamX sa (emitS s b) laz (ofSure surQ) surP := fun hG => by
  obtain ⟨a1, a2, a3⟩ := hG.1.emitRe hok hoks hso hU hcond hre b (fun x hx => (hb x hx).imp id (fun ⟨hc, hm⟩ => by
    have e : unproxy sa.g.cond x = x := by simp [unproxy, hc]
    rw [e]; exact hm.elim (fun hm => hG.2.1 x (Or.inl hm)) id))
    (fun x hx => (hbp x hx).imp id (fun ⟨hc, hm⟩ => by
    have e : unproxy sa.g.cond x = x := by simp [unproxy, hc]
    rw [e]; exact hm.elim (fun hm => hG.2.1 x (Or.inl hm)) id))
  have hn : ∀ x, (sa.g.re ≤ x ∨ x ∈ flattenNeed laz.sure.ned ∨ NoFam sa x) → NoFam (emitS s b) x := fun x h =>
    a3.noFam (h.elim (NoFam.of_ge hok) (fun h => h.elim (fun hm => hG.2.1 x (Or.inl hm)) id))
  exact ⟨⟨FamG.ofSureFree a1 (fun x hx => hn x (hq x hx)), a2⟩, fun x hx => hn x (hp x hx)⟩

/-- **No step in front of the two parts**: the goals of the two parts are sure needs of registers of the goal. -/
theorem FamX.refl {s : GenSf TM} {laz : Lazy LS} {surQ surP : Sure LS}
    (hq : ∀ x ∈ flattenNeed surQ.ned, x ∈ flattenNeed laz.sure.ned)
    (hp : ∀ x ∈ flattenNeed surP.ned, x ∈ flattenNeed laz.sure.ned) :
    FamX s s laz (ofSure surQ) surP := fun hG =>
  ⟨⟨FamG.ofSureFree hG.1 (fun x hx => hG.2.1 x (Or.inl (hq x hx))), FamFr.refl s⟩,
    fun x hx => hG.2.1 x (Or.inl (hp x hx))⟩

/-! ## A state with `re-gen` set to another value (thirty-eighth run)

The posts of a call whose registers are made before `+kerf` have their base state with `re-gen` set back
(`rew` of `RunCallN.lean`).  The families do not read `re-gen`; the frame of the families reads it as a bound. -/

theorem Home.reSet {s : GenSf TM} {N o : Nat} {c : SoftCall} {x : Nat} :
    Home s o c x ↔ Home (⟨{ s.g with re := N }, s.soft, s.sofp⟩ : GenSf TM) o c x :=
  ⟨fun H => ⟨fun y b hb => H.blk y b hb, fun ep body b hk ha hb => H.epi ep body b hk ha hb,
      fun y e' he' => H.src y e' he', fun y e' he' => H.ned y e' he', fun y e' he' => H.pro y e' he', H.nprox,
      fun k c' hk => H.ndef k c' hk, fun y e' he' => H.oth y e' he', fun y b hb => H.par y b hb⟩,
    fun H => ⟨fun y b hb => H.blk y b hb, fun ep body b hk ha hb => H.epi ep body b hk ha hb,
      fun y e' he' => H.src y e' he', fun y e' he' => H.ned y e' he', fun y e' he' => H.pro y e' he', H.nprox,
      fun k c' hk => H.ndef k c' hk, fun y e' he' => H.oth y e' he', fun y b hb => H.par y b hb⟩⟩

theorem FamHome.reSet {s : GenSf TM} {N : Nat} :
    FamHome s ↔ FamHome (⟨{ s.g with re := N }, s.soft, s.sofp⟩ : GenSf TM) :=
  ⟨fun h o c hc x hf => Home.reSet.1 (h o c hc x hf), fun h o c hc x hf => Home.reSet.2 (h o c hc x hf)⟩

theorem FamG.reSet {s : GenSf TM} {N : Nat} {laz : Lazy LS} :
    FamG s laz ↔ FamG (⟨{ s.g with re := N }, s.soft, s.sofp⟩ : GenSf TM) laz :=
  ⟨fun h => ⟨FamHome.reSet.1 h.1, h.2.1, h.2.2⟩, fun h => ⟨FamHome.reSet.2 h.1, h.2.1, h.2.2⟩⟩

/-- The frame from a state holds from the state with `re-gen` set lower. -/
theorem FamFr.reL {s sb : GenSf TM} {N : Nat} (h : FamFr s sb) (hN : N ≤ s.g.re) :
    FamFr (⟨{ s.g with re := N }, s.soft, s.sofp⟩ : GenSf TM) sb :=
  ⟨fun o c' x hc hf hx => h.old o c' x hc hf (Nat.lt_of_lt_of_le hx hN), fun o c x hc hf => h.grow o c x hc hf⟩

/-- The frame from a state with `re-gen` set higher holds from the state. -/
theorem FamFr.ofReL {s sb : GenSf TM} {N : Nat}
    (h : FamFr (⟨{ s.g with re := N }, s.soft, s.sofp⟩ : GenSf TM) sb) (hN : s.g.re ≤ N) : FamFr s sb :=
  ⟨fun o c' x hc hf hx => h.old o c' x hc hf (Nat.lt_of_lt_of_le hx hN), fun o c x hc hf => h.grow o c x hc hf⟩

/-- The frame to a state is the frame to the state with `re-gen` set to another value. -/
theorem FamFr.reR {sa s : GenSf TM} {N : Nat} (h : FamFr sa s) :
    FamFr sa (⟨{ s.g with re := N }, s.soft, s.sofp⟩ : GenSf TM) :=
  ⟨fun o c' x hc hf hx => h.old o c' x hc hf hx, fun o c x hc hf => h.grow o c x hc hf⟩

end Formalization.SkaModel.RunSpec
