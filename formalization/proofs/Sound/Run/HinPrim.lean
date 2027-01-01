import proofs.Sound.Run.HinCore

/-! # The primitives of the walk: their frames and their values

The definitions that read or write the state directly, the lifts, and the pure functions that make ops: one frame
`fr_foo` each, by hand, and a value `vl_foo` where the step hands back a label.  Four write `blocks`:

* `emit` writes at `bo-gen`, where no block is (`Fresh`): the frame is free, and the value is the block's own
  text (`vl_emit`: a block without hint ops whose terminator is content at `h` is safe at `h`).
* `addOps` puts ops without hints in front of a block: the block steps the stack as before.
* `jabBlock` with a gate that keeps the body, the targets and the kind of the terminator (`Skel`).
* `emir` and `insertHop` have no frame of their own: `emir` is sound only at a free label, `insertHop` only behind
  the blocks of `+meet-lax`.  They are in `forkPre` and `meetLaxPre` (`proofs/Sound/Run/HinDefs.lean`). -/

namespace Formalization.SkaModel.HK

open Nock Formalization.SkaModel Formalization.SkaModel.Comp

variable {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map] {G : GP} {h : List Hin}

/-- A step of `CM` that leaves `blocks` and the mode as they were and does not lower `bo-gen`. -/
theorem Fr.of_same {α : Type} [Hk α] {f : CM Map α}
    (hf : ∀ g a g', f g = some (a, g') → g'.blocks = g.blocks ∧ g'.drop = g.drop ∧ g.bo ≤ g'.bo ∧ Hk.ok1 G a) :
    Fr G Fresh (Emb G) f :=
  ⟨fun g a g' e => by
    obtain ⟨hb, hd, hbo, ha⟩ := hf g a g' e
    refine ⟨ha, fun w => ⟨hd ▸ w.1, fun o ho => ?_⟩, fun _ hi o b hg => hi o b (hb ▸ hg)⟩
    rw [hb]; exact w.2 o (Nat.le_trans hbo ho)⟩

/-! ## The pure functions that make ops -/

@[hk_simp] theorem ok1_laxPartsOps (g r : Nat) : Hk.ok1 G (laxPartsOps g r) = True :=
  eq_true (by simp [laxPartsOps, hk_simp])

@[hk_simp] theorem ok1_laxWholeOps (src g r : Nat) (a t : Need) : Hk.ok1 G (laxWholeOps src g r a t) = True :=
  eq_true (by simp [laxWholeOps, hk_simp])

@[hk_simp] theorem ok1_laxWholeOps_tail (src g r : Nat) (a t : Need) :
    Hk.ok1 G (laxWholeOps src g r a t).tail = True :=
  eq_true (ok1_tail (of_eq_true (ok1_laxWholeOps src g r a t)))

/-- `call-op`: a call, never a hint. -/
@[simp, hk_simp] theorem hq_callOp (b : Bell) (key : Option Noun) (pes : Option Nat) (subV : List Nat) (pro : Nat) :
    hq (callOp b key pes subV pro) = true := by
  unfold callOp; split <;> rfl

@[simp, hk_simp] theorem hq_callOpR (b : Bell) (rin : Option Ring) (key : Option Noun) (pes : Option Nat)
    (subV : List Nat) (pro : Nat) : hq (callOpR b rin key pes subV pro) = true := by
  unfold callOpR; split <;> first | rfl | (split <;> rfl)

/-- `jump-op` ends the activation: no hint is open at it. -/
@[hk_simp] theorem ok2_jumpOpR (b : Bell) (rin : Option Ring) (pes : Option Nat) (subV : List Nat) :
    Hk.ok2 G h (jumpOpR b rin pes subV) = (h = []) := by
  unfold jumpOpR
  split
  · exact propext (ok2_jmp_fin _ _)
  · exact propext (ok2_jsp _ _)
  · exact propext (ok2_jmf _ _ _)
  · exact propext (ok2_jsf _ _ _)

/-! ## The state primitives of `CM` -/

theorem fr_re : Hk.ok1 G (@Comp.re Map) := Fr.of_same fun s a s' e => by
  cases e; exact ⟨rfl, rfl, Nat.le_refl _, trivial⟩

theorem fr_oo : Hk.ok1 G (@Comp.oo Map) := Fr.of_same fun s a s' e => by
  cases e; exact ⟨rfl, rfl, Nat.le_succ _, trivial⟩

theorem fr_idM : Hk.ok1 G (@Comp.idM Map) := Fr.of_same fun s a s' e => by
  cases e; exact ⟨rfl, rfl, Nat.le_refl _, trivial⟩

theorem fr_getCond : Hk.ok1 G (@Comp.getCond Map) := Fr.of_same fun s a s' e => by
  cases e; exact ⟨rfl, rfl, Nat.le_refl _, trivial⟩

theorem fr_crashM {α : Type} [Hk α] : Fr G Fresh (Emb G) (crashM : CM Map α) := Fr.none

theorem vl_crashM {α : Type} {Q : α → Prop} : Val G h Fresh (Emb G) (crashM : CM Map α) Q := Val.none

theorem fr_liftO {α : Type} [Hk α] {x : Option α} (hx : Hk.ok1 G x) :
    Fr G Fresh (Emb G) (liftO x : CM Map α) := Fr.optMap hx

theorem vl_liftO {α : Type} {x : Option α} {Q : α → Prop} (hx : ∀ a, x = some a → Q a) :
    Val G h Fresh (Emb G) (liftO x : CM Map α) Q := Val.optMap hx

theorem fr_setTag : Hk.ok1 G (@Comp.setTag Map _) := fun o _ region _ => Fr.of_same fun s a s' e => by
  cases e; refine ⟨?_, ?_, ?_, trivial⟩ <;> split <;> first | rfl | exact Nat.le_refl _

theorem fr_copyTag : Hk.ok1 G (@Comp.copyTag Map _) := fun frm _ tos _ => Fr.of_same fun s a s' e => by
  unfold copyTag at e
  split at e
  · cases e; exact ⟨rfl, rfl, Nat.le_refl _, trivial⟩
  · cases hg : HoonMap.get s.tags frm with
    | none => rw [hg] at e; exact nomatch e
    | some region => rw [hg] at e; cases e; exact ⟨rfl, rfl, Nat.le_refl _, trivial⟩

theorem fr_proxy : Hk.ok1 G (@Comp.proxy Map _) := fun r _ o _ => Fr.of_same fun s a s' e => by
  unfold proxy at e
  dsimp only at e
  split at e
  · cases e; exact ⟨rfl, rfl, Nat.le_refl _, trivial⟩
  · cases hg : HoonMap.get s.tags o with
    | none => rw [hg] at e; exact nomatch e
    | some region => rw [hg] at e; cases e; exact ⟨rfl, rfl, Nat.le_refl _, trivial⟩

theorem fr_sectStep : Hk.ok1 G (@Comp.sectStep Map _) := fun rid _ yes _ made _ acc _ k _ =>
  Fr.of_same fun s a s' e => by
    unfold sectStep at e
    split at e
    · cases e; exact ⟨rfl, rfl, Nat.le_refl _, HkT1.t1 _ _⟩
    · split at e
      · cases e; exact ⟨rfl, rfl, Nat.le_refl _, HkT1.t1 _ _⟩
      · split at e
        · cases e; exact ⟨rfl, rfl, Nat.le_refl _, HkT1.t1 _ _⟩
        · dsimp only at e; cases e; exact ⟨rfl, rfl, Nat.le_refl _, HkT1.t1 _ _⟩

/-! ## The writers of `blocks` -/

/-- What `+emit` does to the state. -/
theorem emit_spec {b : Blob} {g g' : Gen Map} {a : Nat} (e : emit b g = some (a, g')) :
    a = g.bo ∧ g'.bo = g.bo + 1 ∧ g'.drop = g.drop ∧
      g'.blocks = (if g.drop then g.blocks else HoonMap.put g.blocks g.bo b) := by
  have e' : some (g.bo, (if g.drop then ({ g with bo := g.bo + 1 } : Gen Map)
      else { g with bo := g.bo + 1, blocks := HoonMap.put g.blocks g.bo b })) = some (a, g') := e
  cases e'
  cases hd : g.drop <;> simp [hd]

/-- A block of a state with `Fresh` is below `bo-gen`. -/
theorem Fresh.lt {g : Gen Map} (w : Fresh g) {o : Nat} {b : Blob} (hb : HoonMap.get g.blocks o = some b) :
    o < g.bo := by
  apply Nat.lt_of_not_le
  intro hle
  rw [w.2 o hle] at hb
  cases hb

theorem fr_emit (b : Blob) : Fr G Fresh (Emb G) (emit b : CM Map Nat) := ⟨fun g a g' e => by
  obtain ⟨-, hbo, hd, hb⟩ := emit_spec e
  refine ⟨trivial, fun w => ⟨hd ▸ w.1, fun o ho => ?_⟩, fun w hi o bo hg => ?_⟩
  · rw [hb, w.1]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [HoonMap.get_put, ite_eq_right (by omega)]; exact w.2 o (by omega)
  · have hlt := w.lt hg
    refine hi o bo ?_
    rw [hb, w.1]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [HoonMap.get_put, ite_eq_right (by omega)]; exact hg⟩

/-- **The value of `+emit`**, whatever the block holds: the label is safe wherever the text of the block says. -/
theorem vl_emit_gen (b : Blob) :
    Val G h Fresh (Emb G) (emit b : CM Map Nat) (fun o => ∀ h', MidG G b h' → G o h') :=
  ⟨fun g a g' e w hi h' hm => by
    obtain ⟨ha, -, hd, hb⟩ := emit_spec e
    simp only [w.1, Bool.false_eq_true, ↓reduceIte] at hb
    refine (hi a b ?_ h').2 hm
    rw [hb, ha, HoonMap.get_put, ite_eq_left rfl]⟩

/-- **The value of `+emit`** of a block without hint ops whose terminator is content at `h`. -/
theorem vl_emit (b : Blob) (hb1 : Hk.ok1 G b) (hb2 : Hk.ok2 G h b) :
    Val G h Fresh (Emb G) (emit b : CM Map Nat) (fun o => G o h) :=
  Val.mono (vl_emit_gen b) (fun _ ha => ha h ((MidG.quiet hb1).2 hb2))

theorem fr_addOps : Hk.ok1 G (@Comp.addOps Map _) := fun o _ ops hops => ⟨fun g a g' e => by
  unfold addOps at e
  split at e
  · cases e; exact ⟨trivial, id, fun _ hi => hi⟩
  · cases hg : HoonMap.get g.blocks o with
    | none => rw [hg] at e; exact nomatch e
    | some b =>
      rw [hg] at e; cases e
      refine ⟨trivial, fun w => ⟨w.1, fun o' ho' => ?_⟩, fun w hi o' b' hg' => ?_⟩
      · have ho'' : g.bo ≤ o' := ho'
        show HoonMap.get (HoonMap.put g.blocks o _) o' = none
        rw [HoonMap.get_put, ite_eq_right (by have := w.lt hg; omega)]; exact w.2 o' ho''
      · by_cases ho : o' = o
        · subst ho
          have hbb : b = b' := Option.some.inj (hg.symm.trans hg')
          subst hbb
          intro st
          have h1 := hi o' _ (show HoonMap.get (HoonMap.put g.blocks o' _) o' = some _ from by
            rw [HoonMap.get_put, ite_eq_left rfl]) st
          rw [h1]
          unfold MidG
          show (∃ h', stepHin (ops ++ b.body) st = some h' ∧ _) ↔ _
          rw [stepHin_front hops]
        · exact hi o' b' (show HoonMap.get (HoonMap.put g.blocks o _) o' = some b' from by
            rw [HoonMap.get_put, ite_eq_right ho]; exact hg')⟩

/-- Two blocks with the same body, the same targets and the same kind of terminator. -/
def Skel (b b' : Blob) : Prop :=
  b'.body = b.body ∧ endsAct b'.fin = endsAct b.fin ∧
    (Opt.getJmps b'.fin).map (·.there) = (Opt.getJmps b.fin).map (·.there)

theorem fin2_skel {t t' : Termin} (he : endsAct t' = endsAct t)
    (hj : (Opt.getJmps t').map (·.there) = (Opt.getJmps t).map (·.there)) (st : List Hin) :
    fin2 G st t' ↔ fin2 G st t := by
  have key : ∀ l l' : List Jmp, l'.map (·.there) = l.map (·.there) →
      ((∀ j, j ∈ l' → G j.there st) ↔ ∀ j, j ∈ l → G j.there st) := by
    intro l l' hm
    have h1 : ∀ l : List Jmp, (∀ j, j ∈ l → G j.there st) ↔ ∀ x, x ∈ l.map (·.there) → G x st := by
      intro l
      simp only [List.mem_map]
      exact ⟨fun hh x ⟨j, hj, e⟩ => e ▸ hh j hj, fun hh j hj => hh _ ⟨j, hj, rfl⟩⟩
    rw [h1 l', h1 l, hm]
  unfold fin2
  rw [he, key _ _ hj]

theorem Skel.mid {b b' : Blob} (hs : Skel b b') (st : List Hin) : MidG G b' st ↔ MidG G b st := by
  unfold MidG
  rw [hs.1]
  exact exists_congr fun h' => and_congr Iff.rfl (fin2_skel hs.2.1 hs.2.2 h')

/-- `~(jab by blocks)` with a gate that keeps the skeleton of the block. -/
theorem fr_jabBlock (o : Nat) (f : Blob → Option Blob) (hf : ∀ b b', f b = some b' → Skel b b') :
    Fr G Fresh (Emb G) (jabBlock o f : CM Map Unit) := ⟨fun g a g' e => by
  unfold jabBlock at e
  cases hg : HoonMap.get g.blocks o with
  | none => rw [hg] at e; exact nomatch e
  | some b =>
    rw [hg] at e
    dsimp only [Option.bind] at e
    cases hfb : f b with
    | none => rw [hfb] at e; exact nomatch e
    | some b1 =>
      rw [hfb] at e; cases e
      refine ⟨trivial, fun w => ⟨w.1, fun o' ho' => ?_⟩, fun w hi o' b' hg' => ?_⟩
      · have ho'' : g.bo ≤ o' := ho'
        show HoonMap.get (HoonMap.put g.blocks o _) o' = none
        rw [HoonMap.get_put, ite_eq_right (by have := w.lt hg; omega)]; exact w.2 o' ho''
      · by_cases ho : o' = o
        · subst ho
          have hbb : b = b' := Option.some.inj (hg.symm.trans hg')
          subst hbb
          intro st
          rw [hi o' b1 (show HoonMap.get (HoonMap.put g.blocks o' b1) o' = some b1 from by
            rw [HoonMap.get_put, ite_eq_left rfl]) st]
          exact (hf _ _ hfb).mid st
        · exact hi o' b' (show HoonMap.get (HoonMap.put g.blocks o b1) o' = some b' from by
            rw [HoonMap.get_put, ite_eq_right ho]; exact hg')⟩

theorem lensHop_skel (args : List (Option Nat)) (b b' : Blob) (e : lensHop args b = some b') : Skel b b' := by
  unfold lensHop at e
  split at e
  · rename_i t ht
    cases e
    exact ⟨rfl, by rw [ht]; rfl, by rw [ht]; rfl⟩
  · exact nomatch e

/-! ## The lifts and the state primitives of `CMS` -/

theorem fr_liftS {α : Type} [Hk α] {m : CM Map α} (hm : Fr G Fresh (Emb G) m) :
    Fr G (fun s : GenSf Map => Fresh s.g) (fun s => Emb G s.g) (liftS m) :=
  ⟨fun s a s' e => by
    unfold liftS at e
    cases hms : m s.g with
    | none => rw [hms] at e; exact nomatch e
    | some p =>
      rw [hms] at e; cases e
      exact hm.keep s.g p.1 p.2 hms⟩

theorem vl_liftS {α : Type} {m : CM Map α} {Q : α → Prop} (hm : Val G h Fresh (Emb G) m Q) :
    Val G h (fun s : GenSf Map => Fresh s.g) (fun s => Emb G s.g) (liftS m) Q :=
  ⟨fun s a s' e => by
    unfold liftS at e
    cases hms : m s.g with
    | none => rw [hms] at e; exact nomatch e
    | some p =>
      rw [hms] at e; cases e
      exact hm.keep s.g p.1 p.2 hms⟩

theorem fr_crashS {α : Type} [Hk α] :
    Fr G (fun s : GenSf Map => Fresh s.g) (fun s => Emb G s.g) (crashS : CMS Map α) := Fr.none

theorem vl_crashS {α : Type} {Q : α → Prop} :
    Val G h (fun s : GenSf Map => Fresh s.g) (fun s => Emb G s.g) (crashS : CMS Map α) Q := Val.none

theorem fr_withSoft {α : Type} [Hk α] {k : (Nat → Bool) → CMS Map α}
    (hk : ∀ sf, Fr G (fun s : GenSf Map => Fresh s.g) (fun s => Emb G s.g) (k sf)) :
    Fr G (fun s : GenSf Map => Fresh s.g) (fun s => Emb G s.g) (withSoft k) :=
  ⟨fun s a s' e => (hk s.isSoft).keep s a s' e⟩

theorem vl_withSoft {α : Type} {k : (Nat → Bool) → CMS Map α} {Q : α → Prop}
    (hk : ∀ sf, Val G h (fun s : GenSf Map => Fresh s.g) (fun s => Emb G s.g) (k sf) Q) :
    Val G h (fun s : GenSf Map => Fresh s.g) (fun s => Emb G s.g) (withSoft k) Q :=
  ⟨fun s a s' e => (hk s.isSoft).keep s a s' e⟩

theorem fr_sofpGet : Hk.ok1 G (@Comp.sofpGet Map _) := fun l _ => Fr.of_g fun s a s' e => by
  cases e; exact ⟨rfl, HkT1.t1 _ _⟩

theorem fr_softEnd : Hk.ok1 G (@Comp.softEnd Map _) := fun l _ => Fr.of_g fun s a s' e => by
  cases e; exact ⟨rfl, trivial⟩

theorem fr_softNew : Hk.ok1 G (@Comp.softNew Map _) :=
  fun o _ kin _ b _ rin _ ned _ sur _ pros _ ret _ out _ aux _ key _ => Fr.of_g fun s a s' e => by
    cases e; exact ⟨rfl, trivial⟩

theorem fr_softHead : Hk.ok1 G (@Comp.softHead Map _) := fun o _ => Fr.of_g fun s a s' e => by
  unfold softHead at e
  cases hg : HoonMap.get s.soft o with
  | none => rw [hg] at e; exact nomatch e
  | some c => rw [hg] at e; cases e; exact ⟨rfl, trivial⟩

theorem fr_softSaneGot : Hk.ok1 G (@Comp.softSaneGot S _ Map _) := fun l _ sur _ => Fr.of_g fun s a s' e => by
  unfold softSaneGot at e
  cases hg : HoonMap.get s.sofp l with
  | none => rw [hg] at e; exact nomatch e
  | some p =>
    rw [hg] at e
    dsimp only [Option.bind] at e
    split at e
    · cases e; exact ⟨rfl, trivial⟩
    · exact nomatch e

theorem fr_softAsk : Hk.ok1 G (@Comp.softAsk Map _) := fun l _ src _ ned _ x _ => Fr.of_g fun s a s' e => by
  unfold softAsk at e
  split at e
  · cases e; exact ⟨rfl, trivial⟩
  · cases h1 : HoonMap.get s.sofp l with
    | none => rw [h1] at e; exact nomatch e
    | some p =>
      rw [h1] at e
      dsimp only [Option.bind] at e
      cases h2 : softRel p.node p.pre x with
      | none => rw [h2] at e; exact nomatch e
      | some np =>
        rw [h2] at e
        dsimp only at e
        cases h3 : HoonMap.get s.soft p.o with
        | none => rw [h3] at e; exact nomatch e
        | some c => rw [h3] at e; cases e; exact ⟨rfl, trivial⟩

theorem fr_softName : Hk.ok1 G (@Comp.softName Map _) := fun p _ => by
  unfold softName
  refine Fr.bind (fr_liftS fr_oo) (fun n _ => Fr.of_g fun s a s' e => ?_)
  cases e; exact ⟨rfl, trivial⟩

end Formalization.SkaModel.HK
