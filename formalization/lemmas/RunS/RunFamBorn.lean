import lemmas.RunS.RunFamUse
import lemmas.RunS.RunFamGate
import lemmas.RunS.RunBorn
import lemmas.RunS.RunKernSoft

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]
variable {blQ : Type} {blT : Formalization.SkaModel.Frame → blQ} {blO : Formalization.SkaModel.Frame → Formalization.SkaModel.Frame} {blG : Formalization.SkaModel.Trace → Prop} [Formalization.SkaModel.RunSpec.BlurAt blT blO blG]

/-!
# The pass of (HOME): the birth of a soft call (track RN1, Fable 5.2, run 36)

`bornS s1 B c region` (`RunBorn.lean`) is the state after `+emit` of the block `B` of the call at the old
`bo-gen`, `+soft-new` of the record `c` and `+soft-bond`: three hop blocks, the call rekeyed at the block of its
bond `bo + 2`, with no request.  The family of the new call is the registers of the callee's need.

* `FamHome.born`: (FAM-HOME) behind the birth.  It asks that the registers of `B`, as the open code reads them,
  are in no family; that the registers of the callee's need are in no family and are AT HOME OF THE CALL TO BE in
  the state before (`Home s1 (bo + 2) (bornRec c bo)`: named by no block but the epilogue of a deferred `%mean`,
  source of no request, no `pro`, no proxy, what no proxy stands for); and of a call of kind 0 that its `pro` is
  in no family and no register of its need.
* The frame is NOT `FamFr`: the registers of the callee's need are below `re-gen` of the state before (the law
  made them some steps earlier), and they are in the family of a call that the state before does not have.  The
  second and third clause of the conclusion say what holds; `FamFr.ofBorn` gives `FamFr sa (bornS ..)` from
  `FamFr sa s1` for a state `sa` where those registers are new.

NOTE for the sites (RESUME FABLE-35, item 1): at the birth of a deferred `%mean` the registers of `subNed` are
named by the epilogue block since its `+emit`; that is what the exception of `Home.blk` at the epilogue allows.
-/

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.Raw.SectCountCheck
open Formalization.Compiler (TreapMap)
open Lazy

theorem bregs_hopB (t : Nat) : bregs (hopB t) = [] := by
  simp [bregs, hopB, Opt.finRegs, Opt.jmpRegs, jmp0]

/-- **(FAM-HOME) across the birth of a soft call**, and what is in a family behind it. -/
theorem FamHome.born {s1 : GenSf TM} (h : FamHome s1) (hok : StOK s1) (B : Blob) (c : SoftCall)
    (region : List Nat) (hpl : c.plain = s1.g.bo) (hq : c.req = [])
    (hep : c.kin = 2 → ∀ ep body, c.aux = some (ep, body) → ep < s1.g.bo)
    (hB : ∀ x ∈ bregs (renBlob (unproxy s1.g.cond) B), NoFam s1 x)
    (hN : ∀ x ∈ flattenNeed c.ned, NoFam s1 x)
    (hH : ∀ x ∈ flattenNeed c.ned, Home s1 (s1.g.bo + 2) (bornRec c s1.g.bo) x)
    (hpro : c.kin = 0 → NoFam s1 c.pro ∧ c.pro ∉ flattenNeed c.ned) (hBp : B.par = [] := by rfl) :
    FamHome (bornS s1 B c region) ∧
    (∀ o c' x, HoonMap.get (bornS s1 B c region).soft o = some c' → Fam (bornS s1 B c region) o c' x →
      (o = s1.g.bo + 2 ∧ x ∈ flattenNeed c.ned) ∨ ∃ c0, HoonMap.get s1.soft o = some c0 ∧ Fam s1 o c0 x) ∧
    (∀ o c0 x, HoonMap.get s1.soft o = some c0 → Fam s1 o c0 x →
      ∃ c', HoonMap.get (bornS s1 B c region).soft o = some c' ∧ Fam (bornS s1 B c region) o c' x) := by
  -- an old block of the open code
  have unpOld : ∀ k, k < s1.g.bo → HoonMap.get (unpM (bornS s1 B c region).g) k = HoonMap.get (unpM s1.g) k :=
    fun k hk => by
      rw [bornS_unpM, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  -- a block of the open code behind the birth: a hop block, the block of the call, or an old block
  have unpC : ∀ k b, HoonMap.get (unpM (bornS s1 B c region).g) k = some b →
      bregs b = [] ∨ (k = s1.g.bo ∧ b = renBlob (unproxy s1.g.cond) B) ∨
        (k < s1.g.bo ∧ HoonMap.get (unpM s1.g) k = some b) := by
    intro k b hb
    rw [bornS_unpM] at hb
    split at hb
    · cases hb; exact Or.inl (bregs_hopB _)
    split at hb
    · cases hb; exact Or.inl (bregs_hopB _)
    split at hb
    · cases hb; exact Or.inl (bregs_hopB _)
    split at hb
    · rename_i hk; cases hb; exact Or.inr (Or.inl ⟨hk, rfl⟩)
    · exact Or.inr (Or.inr ⟨hok.gok.unp_lt hb, hb⟩)
  -- its parameters: none, or those of an old block
  have parC : ∀ k b, HoonMap.get (unpM (bornS s1 B c region).g) k = some b →
      b.par = [] ∨ (k < s1.g.bo ∧ HoonMap.get (unpM s1.g) k = some b) := by
    intro k b hb
    rw [bornS_unpM] at hb
    split at hb
    · cases hb; exact Or.inl rfl
    split at hb
    · cases hb; exact Or.inl rfl
    split at hb
    · cases hb; exact Or.inl rfl
    split at hb
    · cases hb; exact Or.inl (by simp [renBlob, hBp])
    · exact Or.inr ⟨hok.gok.unp_lt hb, hb⟩
  -- a call behind the birth: the new one, or an old one
  have softC : ∀ o c', HoonMap.get (bornS s1 B c region).soft o = some c' →
      (o = s1.g.bo + 2 ∧ c' = bornRec c s1.g.bo) ∨ (o < s1.g.bo ∧ HoonMap.get s1.soft o = some c') := by
    intro o c' hc'
    rw [bornS_soft] at hc'
    split at hc'
    · rename_i ho; cases hc'; exact Or.inl ⟨ho, rfl⟩
    split at hc'
    · cases hc'
    · exact Or.inr ⟨hok.key_lt hc', hc'⟩
  have softOld : ∀ o c0, HoonMap.get s1.soft o = some c0 →
      HoonMap.get (bornS s1 B c region).soft o = some c0 := fun o c0 hc0 => by
    have := hok.key_lt hc0
    rw [bornS_soft, if_neg (by omega), if_neg (by omega)]; exact hc0
  -- the families
  have famNew : ∀ x, Fam (bornS s1 B c region) (s1.g.bo + 2) (bornRec c s1.g.bo) x ↔ x ∈ flattenNeed c.ned := by
    intro x
    constructor
    · intro hf
      rcases hf with h1 | ⟨q, hq', _⟩ | ⟨b, hb, h1⟩
      · exact h1
      · have hq'' : q ∈ c.req := hq'
        rw [hq] at hq''; cases hq''
      · rw [bornS_unpM, if_neg (by omega), if_pos rfl] at hb
        cases hb
        simp [hopB] at h1
    · exact fun hx => Or.inl hx
  have famOld : ∀ o c0 x, o < s1.g.bo → (Fam (bornS s1 B c region) o c0 x ↔ Fam s1 o c0 x) := fun o c0 x ho => by
    unfold Fam; rw [unpOld o ho]
  refine ⟨fun o c' hc' x hf => ?_, fun o c' x hc' hf => ?_, fun o c0 x hc0 hf =>
    ⟨c0, softOld o c0 hc0, (famOld o c0 x (hok.key_lt hc0)).2 hf⟩⟩
  · rcases softC o c' hc' with ⟨rfl, rfl⟩ | ⟨ho, hc0⟩
    · -- the new call
      have hx := (famNew x).1 hf
      have HH := hH x hx
      refine ⟨fun y b hb hhome hxb => ?_, fun ep body b hk ha hb hxb => ?_, fun y e' he' q hq' => ?_,
        fun y e' he' hne => ?_, fun y e' he' hk => ?_, HH.nprox, HH.ndef, fun y e' he' hne q hq' => ?_,
        fun y b hb hxb => ?_⟩
      rotate_right
      · rcases parC y b hb with h1 | ⟨_, h1⟩
        · rw [h1] at hxb; cases hxb
        · exact HH.par y b h1 hxb
      · rcases unpC y b hb with h1 | ⟨h1, _⟩ | ⟨_, h1⟩
        · have hxb' : x ∈ bregs b := hxb
          rw [h1] at hxb'; cases hxb'
        · exact hhome (Or.inr (Or.inl (by rw [h1]; exact hpl.symm)))
        · exact HH.blk y b h1 hhome hxb
      · have hlt := hep hk ep body ha
        rw [unpOld ep hlt] at hb
        exact HH.epi ep body b hk ha hb hxb
      · rcases softC y e' he' with ⟨_, rfl⟩ | ⟨_, h1⟩
        · have hq'' : q ∈ c.req := hq'
          rw [hq] at hq''; cases hq''
        · exact HH.src y e' h1 q hq'
      · rcases softC y e' he' with ⟨h1, _⟩ | ⟨_, h1⟩
        · exact absurd h1 hne
        · exact HH.ned y e' h1 hne
      · rcases softC y e' he' with ⟨_, rfl⟩ | ⟨_, h1⟩
        · exact fun e0 => (hpro hk).2 (by rw [show c.pro = x from e0]; exact hx)
        · exact HH.pro y e' h1 hk
      · rcases softC y e' he' with ⟨h1, _⟩ | ⟨_, h1⟩
        · exact absurd h1 hne
        · exact HH.oth y e' h1 hne q hq'
    · -- an old call
      have hf0 := (famOld o c' x ho).1 hf
      have H := h o c' hc0 x hf0
      have nf : ¬ NoFam s1 x := fun n => n o c' hc0 hf0
      refine ⟨fun y b hb hhome hxb => ?_, fun ep body b hk ha hb hxb => ?_, fun y e' he' q hq' => ?_,
        fun y e' he' hne => ?_, fun y e' he' hk => ?_, H.nprox, H.ndef, fun y e' he' hne q hq' => ?_,
        fun y b hb hxb => ?_⟩
      rotate_right
      · rcases parC y b hb with h1 | ⟨_, h1⟩
        · rw [h1] at hxb; cases hxb
        · exact H.par y b h1 hxb
      · rcases unpC y b hb with h1 | ⟨_, h1⟩ | ⟨_, h1⟩
        · have hxb' : x ∈ bregs b := hxb
          rw [h1] at hxb'; cases hxb'
        · have hxb' : x ∈ bregs b := hxb
          rw [h1] at hxb'; exact nf (hB x hxb')
        · exact H.blk y b h1 hhome hxb
      · have hlt := hok.soft.epi o c' hc0 hk ep body ha
        rw [unpOld ep hlt] at hb
        exact H.epi ep body b hk ha hb hxb
      · rcases softC y e' he' with ⟨_, rfl⟩ | ⟨_, h1⟩
        · have hq'' : q ∈ c.req := hq'
          rw [hq] at hq''; cases hq''
        · exact H.src y e' h1 q hq'
      · rcases softC y e' he' with ⟨_, rfl⟩ | ⟨_, h1⟩
        · exact fun hx => nf (hN x hx)
        · exact H.ned y e' h1 hne
      · rcases softC y e' he' with ⟨_, rfl⟩ | ⟨_, h1⟩
        · exact fun e0 => nf (by rw [← show c.pro = x from e0]; exact (hpro hk).1)
        · exact H.pro y e' h1 hk
      · rcases softC y e' he' with ⟨_, rfl⟩ | ⟨_, h1⟩
        · have hq'' : q ∈ c.req := hq'
          rw [hq] at hq''; cases hq''
        · exact H.oth y e' h1 hne q hq'
  · rcases softC o c' hc' with ⟨rfl, rfl⟩ | ⟨ho, hc0⟩
    · exact Or.inl ⟨rfl, (famNew x).1 hf⟩
    · exact Or.inr ⟨c', hc0, (famOld o c' x ho).1 hf⟩

/-- **The frame of the families up to a birth**: from the frame up to the state before the birth, when the
registers of the callee's need are new of the first state. -/
theorem FamFr.ofBorn {sa s1 sb : GenSf TM} (hF : FamFr sa s1) {po : Nat} {ned : Need}
    (hnew : ∀ x ∈ flattenNeed ned, sa.g.re ≤ x)
    (hold : ∀ o c' x, HoonMap.get sb.soft o = some c' → Fam sb o c' x →
      (o = po ∧ x ∈ flattenNeed ned) ∨ ∃ c0, HoonMap.get s1.soft o = some c0 ∧ Fam s1 o c0 x)
    (hgrow : ∀ o c0 x, HoonMap.get s1.soft o = some c0 → Fam s1 o c0 x →
      ∃ c', HoonMap.get sb.soft o = some c' ∧ Fam sb o c' x) : FamFr sa sb :=
  ⟨fun o c' x hc' hf hx => by
    rcases hold o c' x hc' hf with ⟨_, h1⟩ | ⟨c0, hc0, hf0⟩
    · have := hnew x h1; omega
    · exact hF.old o c0 x hc0 hf0 hx,
   fun o c x hc hf => by
    obtain ⟨c0, hc0, hf0⟩ := hF.grow o c x hc hf
    exact hgrow o c0 x hc0 hf0⟩

/-- **(FAM-HOME) across `+soft-ask`** (Hoon line 5397), `FamHome.record` read on the model: the registers of
the need asked for are in the family of the call that the label names, and the source, as the open code reads
it, is in no family. -/
theorem FamHome.softAsk {s s' : GenSf TM} {l src : Nat} {ned : Need} {x : Nat} (h : FamHome s) (hok : StOK s)
    (ha : softAsk l src ned x s = some ((), s')) (hsrc : NoFam s (unproxy s.g.cond src))
    (hned : ∀ p c, HoonMap.get s.sofp l = some p → HoonMap.get s.soft p.o = some c →
      ∀ y ∈ flattenNeed ned, Fam s p.o c y) :
    FamHome s' ∧ FamFr s s' ∧ FamKeep s s' := by
  obtain ⟨p, node, pre, c, hp, _, hc, rfl⟩ := softAsk_some ha hok.nodrop
  exact h.record hok rfl (q := (src, ned, node, pre)) hc
    (by show HoonMap.get (HoonMap.put s.soft p.o _) p.o = _; rw [HoonMap.get_put, if_pos rfl])
    (fun o ho => by show HoonMap.get (HoonMap.put s.soft p.o _) o = _; rw [HoonMap.get_put, if_neg ho])
    hsrc (hned p c hp hc)

/-! ## The birth as the step in front of the two parts of a soft call (thirty-eighth run) -/

/-- A register that occurs nowhere is at home of any call. -/
theorem Unused.home {s : GenSf TM} {x : Nat} (h : Unused s x) (o : Nat) (e : SoftCall) : Home s o e x :=
  ⟨fun y b hb _ => h.blk y b hb,
    fun ep body b _ _ hb hx => by
      rcases List.mem_append.1 hx with hx | hx
      · obtain ⟨p, hp, hxp⟩ := List.mem_flatMap.1 hx
        exact h.blk ep b hb (List.mem_append_left _ (List.mem_flatMap.2 ⟨p, List.dropLast_subset _ hp, hxp⟩))
      · exact h.blk ep b hb (List.mem_append_right _ hx),
    fun y e' he' q hq => ((h.call y e' he').2.2 q hq).1, fun y e' he' _ => (h.call y e' he').1,
    fun y e' he' hk => (h.call y e' he').2.1 hk, h.nprox, fun k c hk => h.ndef k c hk,
    fun y e' he' _ q hq => ((h.call y e' he').2.2 q hq).2, h.par⟩

/-- **The birth of a soft call that is no deferred `%mean`, as the step in front of the two parts**, from the
state `s1` with `re-gen` set back to `R`, where the registers of the callee's need are new: they occur nowhere in
`s1` (`kerf_unusedS`); the block of the call names them and registers of the goal's sure need; behind the birth
the callee's need at the main label is of the family of the new call. -/
theorem FamXL.born {s1 : GenSf TM} {R : Nat} (hok : StOK s1) (hR : R ≤ s1.g.re) (B : Blob) (c : SoftCall)
    (region : List Nat) {laz : Lazy LS} (hpl : c.plain = s1.g.bo) (hq : c.req = []) (hk : c.kin ≠ 2)
    (hB : ∀ x ∈ bregs (renBlob (unproxy s1.g.cond) B), x ∈ flattenNeed laz.sure.ned ∨ x ∈ flattenNeed c.ned)
    (hun : ∀ r ∈ flattenNeed c.ned, Unused s1 r) (hnew : ∀ x ∈ flattenNeed c.ned, R ≤ x)
    (hpro : c.kin = 0 → c.pro ∈ flattenNeed laz.sure.ned ∧ c.pro ∉ flattenNeed c.ned)
    (hBp : B.par = [] := by rfl) :
    FamXL (⟨{ s1.g with re := R }, s1.soft, s1.sofp⟩ : GenSf TM) (bornS s1 B c region) laz (ofSure Sure.bunt)
      (softLaz (s1.g.bo + 4) c.ned) := fun hG => by
  have hH1 : FamHome s1 := FamHome.reSet.2 hG.1
  have hgo : ∀ x ∈ flattenNeed laz.sure.ned, NoFam s1 x := fun x hx => hG.2.1 x (Or.inl hx)
  obtain ⟨hH3, hold, hgrow⟩ := hH1.born hok B c region hpl hq (fun h => absurd h hk)
    (fun x hx => (hB x hx).elim (hgo x) (fun h => (hun x h).noFam))
    (fun x hx => (hun x hx).noFam) (fun x hx => (hun x hx).home _ _)
    (fun h0 => ⟨hgo _ (hpro h0).1, (hpro h0).2⟩) hBp
  have f3 : FamFr (⟨{ s1.g with re := R }, s1.soft, s1.sofp⟩ : GenSf TM) (bornS s1 B c region) :=
    FamFr.ofBorn (FamFr.reL (FamFr.refl s1) hR) hnew hold hgrow
  refine ⟨⟨FamG.ofSureFree hH3 (fun x hx => by cases hx), f3⟩, fun x hx => ?_, fun e he p hp r hr => ?_⟩
  · rcases hx with hx | ⟨e, he, hp, _⟩
    · cases hx
    · have he' : e ∈ [(⟨s1.g.bo + 4, [], ⟨c.ned, HoonSet.empty⟩⟩ : LazyEnt LS)] := he
      rw [List.mem_singleton.1 he', bornS_sofp, if_pos rfl] at hp
      cases hp
  · have he' : e ∈ [(⟨s1.g.bo + 4, [], ⟨c.ned, HoonSet.empty⟩⟩ : LazyEnt LS)] := he
    rw [List.mem_singleton.1 he'] at hp hr
    rw [bornS_sofp, if_pos rfl] at hp
    cases hp
    exact ⟨bornRec c s1.g.bo, by rw [bornS_soft, if_pos rfl], Or.inl hr⟩

/-! ## (NAMES) across the birth of a soft call (Fable 5.2, run 39) -/

/-- **(QUIET) across the birth of a soft call**: the block of the call does not name the register, which is
none of the need of the call and not its product.  The hop blocks name nothing; the new record has no request. -/
theorem Quiet.born {s1 : GenSf TM} {ep x : Nat} (h : Quiet s1 ep x) (hok : StOK s1) (hep : ep < s1.g.bo)
    (B : Blob) (c : SoftCall) (region : List Nat) (hq : c.req = [])
    (hB : x ∉ bregs (renBlob (unproxy s1.g.cond) B)) (hN : x ∉ flattenNeed c.ned)
    (hpro : c.kin = 0 → c.pro ≠ x) : Quiet (bornS s1 B c region) ep x := by
  have unpC : ∀ k b, HoonMap.get (unpM (bornS s1 B c region).g) k = some b →
      bregs b = [] ∨ (k = s1.g.bo ∧ b = renBlob (unproxy s1.g.cond) B) ∨
        (k < s1.g.bo ∧ HoonMap.get (unpM s1.g) k = some b) := by
    intro k b hb
    rw [bornS_unpM] at hb
    split at hb
    · cases hb; exact Or.inl (bregs_hopB _)
    split at hb
    · cases hb; exact Or.inl (bregs_hopB _)
    split at hb
    · cases hb; exact Or.inl (bregs_hopB _)
    split at hb
    · rename_i hk; cases hb; exact Or.inr (Or.inl ⟨hk, rfl⟩)
    · exact Or.inr (Or.inr ⟨hok.gok.unp_lt hb, hb⟩)
  refine ⟨fun y b hb hy hm => ?_, fun b hb hm => ?_, h.nprox, h.ndef, fun y e' he' => ?_⟩
  · rcases unpC y b hb with e | ⟨_, rfl⟩ | ⟨_, hb0⟩
    · have hm' : x ∈ bregs b := hm
      rw [e] at hm'; cases hm'
    · exact hB hm
    · exact h.blk y b hb0 hy hm
  · rcases unpC ep b hb with e | ⟨e, _⟩ | ⟨_, hb0⟩
    · have hm' : x ∈ bregs b := by
        rcases List.mem_append.1 hm with hm | hm
        · obtain ⟨p, hp, hxp⟩ := List.mem_flatMap.1 hm
          exact List.mem_append_left _ (List.mem_flatMap.2 ⟨p, List.dropLast_subset _ hp, hxp⟩)
        · exact List.mem_append_right _ hm
      rw [e] at hm'; cases hm'
    · omega
    · exact h.epi b hb0 hm
  · rw [bornS_soft] at he'
    split at he'
    · cases he'
      exact ⟨hN, hpro, fun q hq' => by
        have hq'' : q ∈ c.req := hq'
        rw [hq] at hq''; cases hq''⟩
    split at he'
    · cases he'
    · exact h.call y e' he'

/-- **(NAMES) across the birth of a soft call at the right end**: the registers that the block of the call
names, those of the need of the call and its product are new of the left end or excused. -/
theorem Names.born {sa s1 : GenSf TM} {R E : Nat → Prop} (h : Names sa s1 R E) (hok : StOK s1)
    (hbo : sa.g.bo ≤ s1.g.bo) (B : Blob) (c : SoftCall) (region : List Nat) (hq : c.req = [])
    (hB : ∀ x ∈ bregs (renBlob (unproxy s1.g.cond) B), sa.g.re ≤ x ∨ R x)
    (hN : ∀ x ∈ flattenNeed c.ned, sa.g.re ≤ x ∨ R x) (hpro : c.kin = 0 → sa.g.re ≤ c.pro ∨ R c.pro) :
    Names sa (bornS s1 B c region) R E :=
  fun x ep hx hr hep hE hq' =>
    (h x ep hx hr hep hE hq').born hok (Nat.lt_of_lt_of_le hep hbo) B c region hq
      (fun hm => (hB x hm).elim (fun h => by omega) hr) (fun hm => (hN x hm).elim (fun h => by omega) hr)
      (fun hk e => (hpro hk).elim (fun h => by omega) (fun h => hr (e ▸ h)))

#print axioms FamXL.born
#print axioms Names.born

end Formalization.SkaModel.RunSpec
