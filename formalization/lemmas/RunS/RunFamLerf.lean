import lemmas.RunS.RunLerfGate
import lemmas.RunS.RunLerfSoft
import lemmas.RunS.RunFamUse
import lemmas.RunS.RunFamGate

/-!
# The pass of (HOME): the gate and the walk of `+lerf` at blocks that are no soft labels (track RN1, Fable 5.2, run 36)

The first laws below the posts that carry (FAM-HOME): `lerfGate_law` hands back (USES) of the gate since this
run (`UseG`, from the law of `+meet`), and here it is read at the state level.

* `FamHome.atLerfGate`: (FAM-HOME), the frame of the families and (FAM-KEEP) across the gate at a block that is a
  home block of no open call, when the registers of `l` and of the entry's need are in no family.
* `FamHome.atLerfWalk`: the same across the walk over the entries (several OLD blocks, so no single `UseG`): by
  induction, the registers of `l` and of the later entries stay in no family by (FAM-KEEP).

No post cites them yet (the site is `lerf` in `RunLerf.lean`).
-/

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.Raw.SectCountCheck
open Formalization.Compiler (TreapMap)
open Lazy

/-- A block that is a home block of no open call is bare. -/
theorem bare_of_noHome {s : GenSf TM} {x : Nat}
    (ho : ∀ o' c, HoonMap.get s.soft o' = some c → ¬ HomeB o' c x) : Bare s x := by
  refine ⟨?_, fun o c hc _ e => ho o c hc (Or.inr (Or.inl e.symm))⟩
  cases hc : HoonMap.get s.soft x with
  | none => rfl
  | some c => exact absurd (Or.inl rfl) (ho x c hc)

/-- **(FAM-HOME) across the gate of `+lerf`** at a block that is a home block of no open call. -/
theorem FamHome.atLerfGate {N : Nat} {l : Need} {s : GenSf TM} {g' : Gen TM} {x : Nat} {sur : Sure LS}
    (h : FamHome s) (hok : StOK s) (hg : lerfGate l x sur s.g = some ((), g')) (pre : GPre N l s.g x sur)
    (ho : ∀ o' c, HoonMap.get s.soft o' = some c → ¬ HomeB o' c x)
    (hl : ∀ y ∈ flattenNeed l, NoFam s y) (hs : ∀ y ∈ flattenNeed sur.ned, NoFam s y) :
    FamHome ⟨g', s.soft, s.sofp⟩ ∧ FamFr s ⟨g', s.soft, s.sofp⟩ ∧ FamKeep s ⟨g', s.soft, s.sofp⟩ := by
  obtain ⟨st, _, _, U⟩ := lerfGate_law hg pre
  obtain ⟨a, b⟩ := h.use hok st U ho (fun y hy => hy.elim (hl y) (hs y))
  exact ⟨a, b, FamKeep.use hok st ho⟩

/-- **(FAM-HOME) across the walk of `+lerf`** over entries at blocks that are home blocks of no open call. -/
theorem FamHome.atLerfWalk {N : Nat} {l : Need} : ∀ (ents : List (LazyEnt LS)) (s : GenSf TM) (g' : Gen TM),
    FamHome s → StOK s → walkEnts (lerfGate l) ents s.g = some ((), g') → WPre N l s.g ents →
    (∀ e ∈ ents, ∀ o' c, HoonMap.get s.soft o' = some c → ¬ HomeB o' c e.o) →
    (∀ y ∈ flattenNeed l, NoFam s y) → (∀ e ∈ ents, ∀ y ∈ flattenNeed e.sure.ned, NoFam s y) →
    FamHome ⟨g', s.soft, s.sofp⟩ ∧ FamFr s ⟨g', s.soft, s.sofp⟩ ∧ FamKeep s ⟨g', s.soft, s.sofp⟩
  | [], s, g', h, _, hw, _, _, _, _ => by
    obtain ⟨_, hgg⟩ := pureC_some hw
    subst hgg
    exact ⟨h, FamFr.refl s, FamKeep.refl s⟩
  | e :: rest, s, g', h, hok, hw, pre, ho, hl, hs => by
    obtain ⟨u, g1, hg, hw'⟩ := bindC_some hw
    obtain ⟨_, hkr⟩ := List.nodup_cons.1 pre.keys
    have gpre : GPre N l s.g e.o e.sure :=
      ⟨pre.ok, pre.ho e (by simp), pre.hN, pre.lreg, pre.sreg e (by simp), pre.nodup e (by simp),
        pre.lax e (by simp)⟩
    obtain ⟨s1, _, _, _⟩ := lerfGate_law hg gpre
    obtain ⟨h1, f1, k1⟩ := h.atLerfGate hok hg gpre (ho e (by simp)) hl (hs e (by simp))
    have hok1 : StOK ⟨g1, s.soft, s.sofp⟩ :=
      s1.okS s rfl hok (fun y _ (hy : y = e.o) => by rw [hy]; exact bare_of_noHome (ho e (by simp)))
    have wpre : WPre N l g1 rest :=
      ⟨s1.ok pre.ok, Nat.le_trans pre.hN s1.re_le,
        fun y hy => ⟨(pre.lreg y hy).1, Nat.lt_of_lt_of_le (pre.lreg y hy).2 s1.re_le⟩, hkr,
        fun e' he' => Nat.lt_of_lt_of_le (pre.ho e' (by simp [he'])) s1.bo_le,
        fun e' he' y hy => by
          have := pre.sreg e' (by simp [he']) y hy
          refine ⟨this.1, ?_⟩
          rw [s1.cond_old y (Nat.lt_of_lt_of_le this.1 pre.hN)]; exact this.2,
        fun e' he' => pre.nodup e' (by simp [he']), fun e' he' => pre.lax e' (by simp [he'])⟩
    obtain ⟨h2, f2, k2⟩ := FamHome.atLerfWalk rest ⟨g1, s.soft, s.sofp⟩ g' h1 hok1 hw' wpre
      (fun e' he' => ho e' (by simp [he'])) (fun y hy => k1.noFam (hl y hy))
      (fun e' he' y hy => k1.noFam (hs e' (by simp [he']) y hy))
    exact ⟨h2, f1.trans f2 s1.re_le, k1.trans k2⟩

/-- **(FAM-HOME) across the gate of `+lerf` at an entry at a soft label** (thirty-seventh run): the registers of
`l` are in no family, those of the entry's need are in the family of the call that the label names ((PEND-FAM)).
The moves go in front of the block of the bond of that call; their destinations are registers of the entry's
need, or NEW registers of the look (`lerfGate_softF`), which join the family: so (FAM-KEEP) holds but for
registers at or above `re-gen` of the state before, in the family of that call. -/
theorem FamHome.atLerfGateS {N : Nat} {l : Need} {s s' : GenSf TM} {x : Nat} {sur : Sure LS} {sp : SoftPart}
    {c : SoftCall} (h : FamHome s) (hg : lerfGateS l x sur s = some ((), s')) (pre : GPreS N l s x sur sp c)
    (hl : ∀ y ∈ flattenNeed l, NoFam s y) (hs : ∀ y ∈ flattenNeed sur.ned, Fam s sp.o c y) :
    FamHome s' ∧ FamFr s s' ∧
      ∀ o c' y, HoonMap.get s'.soft o = some c' → Fam s' o c' y →
        (∃ c0, HoonMap.get s.soft o = some c0 ∧ Fam s o c0 y) ∨ (o = sp.o ∧ s.g.re ≤ y) := by
  have hok := pre.ok
  obtain ⟨st, ok', hso, _, _, K, hu, _, _, T, hT, hTr, hcn, hco, hbo⟩ := lerfGate_softF hg pre
  have hnone : ∀ t : GenSf TM, StOK t → ∀ y, t.g.bo ≤ y → HoonMap.get (unpM t.g) y = none := by
    intro t ht y hy
    rw [get_unpM]
    cases hb : HoonMap.get t.g.blocks y with
    | none => rfl
    | some b => have := (ht.lab y b hb).1; omega
  have hoth : ∀ y, y ≠ sp.o → HoonMap.get (unpM s'.g) y = HoonMap.get (unpM s.g) y := by
    intro y hy
    by_cases hlt : y < s.g.bo
    · exact st.frameU hok.gok y hlt hy
    · rw [hnone s hok y (Nat.le_of_not_lt hlt), hnone s' ok' y (by rw [hbo]; exact Nat.le_of_not_lt hlt)]
  have hpo : HoonMap.get (unpM s'.g) sp.o =
      (HoonMap.get (unpM s.g) sp.o).map fun b => ⟨b.par, K ++ b.body, b.fin⟩ := by
    cases hb : HoonMap.get (unpM s.g) sp.o with
    | none =>
      exfalso
      have hk := hok.soft.key sp.o c pre.call
      rw [get_unpM] at hb
      cases hb0 : HoonMap.get s.g.blocks sp.o with
      | none => rw [hb0] at hk; cases hk
      | some b0 => rw [hb0] at hb; cases hb
    | some b => rw [hu b hb]; rfl
  have hdst : ∀ p ∈ K, ∀ y ∈ famOp p, y ∈ T := by
    intro p hp y hy
    have L := hT p hp
    refine L.dst (d := y) ?_
    cases p <;> first
      | exact L.elim
      | (simp [famOp, Opt.aliasDst] at hy; simp [Opt.aliasDst, hy])
  have hTf : ∀ y ∈ T, Fam s sp.o c y ∨ (s.g.re ≤ y ∧ HoonMap.get s'.g.cond y = none) := fun y hy =>
    (hTr y hy).2.elim (fun h1 => Or.inl (hs y h1)) Or.inr
  have hK : ∀ p ∈ K, ∀ y ∈ Opt.poleRegs p, NoFam s y ∨ Fam s sp.o c y := by
    intro p hp y hy
    rcases (hT p hp).regs y hy with h1 | h1
    · exact Or.inl (hl y h1)
    · rcases hTf y h1 with h2 | h2
      · exact Or.inr h2
      · exact Or.inl (NoFam.of_ge hok h2.1)
  have hKf : ∀ p ∈ K, ∀ y ∈ famOp p, Fam s sp.o c y ∨
      (s.g.re ≤ y ∧ HoonMap.get s'.g.cond y = none ∧ ∀ k d, HoonMap.get s'.g.cond k = some d → d.1 ≠ y) := by
    intro p hp y hy
    have hyT := hdst p hp y hy
    rcases hTf y hyT with h2 | h2
    · exact Or.inl h2
    · refine Or.inr ⟨h2.1, h2.2, fun k d hk e => ?_⟩
      rcases hcn k d hk with h3 | h3
      · have := (hok.cond k d h3).2
        omega
      · exact (hTr y hyT).1 (e ▸ h3.2)
  have hcond : ∀ k d, HoonMap.get s'.g.cond k = some d →
      HoonMap.get s.g.cond k = some d ∨ (NoFam s k ∧ NoFam s d.1) := fun k d hk =>
    (hcn k d hk).elim Or.inl (fun h3 => Or.inr ⟨NoFam.of_ge hok h3.1, hl d.1 h3.2⟩)
  obtain ⟨a, b, k⟩ := h.bond hok hso pre.call hoth hpo hK hKf hcond (fun r hr => unproxy_congr (hco r hr))
  exact ⟨a, b, fun o c' y hc' hf => (k o c' y hc' hf).elim Or.inl (fun h4 => Or.inr ⟨h4.1, h4.2.1⟩)⟩

/-- A register below `re-gen` that is in no family stays in none across a frame of the families. -/
theorem FamFr.noFam {sa sb : GenSf TM} (h : FamFr sa sb) {x : Nat} (n : NoFam sa x) (hx : x < sa.g.re) :
    NoFam sb x := fun o c' hc' hf => by
  obtain ⟨c, hc, hf0⟩ := h.old o c' x hc' hf hx
  exact n o c hc hf0

/-- **(FAM-HOME) across the walk of `+lerf` reading `sofp.gen`** (thirty-seventh run): the registers of `l` are
in no family; an entry at a block is at a home block of no open call and its need is of registers in no family
((OWN), (GOAL-FREE)); the need of an entry at a soft label is of registers of the family of the call that the
label names ((PEND-FAM)). -/
theorem FamHome.atLerfWalkS {N : Nat} {l : Need} : ∀ (ents : List (LazyEnt LS)) (s s' : GenSf TM),
    FamHome s → walkEntsS (lerfGateS l) ents s = some ((), s') → WPreS N l s ents →
    (∀ y ∈ flattenNeed l, NoFam s y) →
    (∀ e ∈ ents, HoonMap.get s.sofp e.o = none →
      (∀ o' c, HoonMap.get s.soft o' = some c → ¬ HomeB o' c e.o) ∧ ∀ y ∈ flattenNeed e.sure.ned, NoFam s y) →
    (∀ e ∈ ents, ∀ sp, HoonMap.get s.sofp e.o = some sp → ∀ y ∈ flattenNeed e.sure.ned,
      ∃ c, HoonMap.get s.soft sp.o = some c ∧ Fam s sp.o c y) →
    FamHome s' ∧ FamFr s s'
  | [], s, s', h, hw, _, _, _, _ => by
    have h' : some ((), s) = some ((), s') := hw
    cases h'
    exact ⟨h, FamFr.refl s⟩
  | e :: rest, s, s', h, hw, pre, hl, hB, hS => by
    have h' : (lerfGateS l e.o e.sure >>= fun _ => walkEntsS (lerfGateS l) rest) s = some ((), s') := hw
    obtain ⟨u, s1, hg, hw'⟩ := bind_some h'
    have hm : e ∈ [e] := List.mem_singleton.2 rfl
    have hme : e ∈ e :: rest := List.mem_cons_self ..
    have hok := pre.ok
    have w1 := lerfW_one hg pre.head
    have one : FamHome s1 ∧ FamFr s s1 := by
      cases hp : HoonMap.get s.sofp e.o with
      | none =>
        obtain ⟨e1, e2, hg0⟩ := twin_lerfGate (D := fun x => x = e.o) l e.o e.sure rfl s () s1 hg
          (fun o ho => by rw [ho]; exact hp)
        obtain ⟨hlt, _⟩ := pre.ho e hme hp
        have es : (⟨s1.g, s.soft, s.sofp⟩ : GenSf TM) = s1 := by
          cases s1 with
          | mk g1 a b =>
            have e1' : a = s.soft := e1
            have e2' : b = s.sofp := e2
            subst e1' e2'; rfl
        obtain ⟨a, b, _⟩ := h.atLerfGate hok hg0
          ⟨hok.gok, hlt, pre.hN, pre.lreg, pre.sreg e hme, pre.nodup e hme, pre.lax e hme⟩
          (hB e hme hp).1 hl (hB e hme hp).2
        rw [es] at a b
        exact ⟨a, b⟩
      | some sp =>
        obtain ⟨c0, hc0⟩ := Option.isSome_iff_exists.1 (hok.sofp e.o sp hp)
        have hnl := pre.piece e hme sp hp c0 hc0
        obtain ⟨a, b, _⟩ := h.atLerfGateS hg
          ⟨hok, pre.hN, pre.lreg, pre.sreg e hme, pre.nodup e hme, hp, hc0, hnl⟩ hl
          (fun y hy => by
            obtain ⟨c, hc, hf⟩ := hS e hme sp hp y hy
            rw [hc0] at hc
            cases hc
            exact hf)
        exact ⟨a, b⟩
    obtain ⟨h1, f1⟩ := one
    obtain ⟨hko, _⟩ := List.nodup_cons.1 pre.keys
    have hsp : ∀ e' ∈ rest, HoonMap.get s1.sofp e'.o = HoonMap.get s.sofp e'.o := fun e' he' =>
      w1.sofp_out e'.o (fun a ha => by
        rw [List.mem_singleton.1 ha]
        exact fun heq => hko (List.mem_map.2 ⟨e', he', heq.symm⟩))
    have hlt : ∀ e' ∈ rest, ∀ y ∈ flattenNeed e'.sure.ned, y < s.g.re := fun e' he' y hy =>
      Nat.lt_of_lt_of_le (pre.sreg e' (List.mem_cons_of_mem _ he') y hy).1 pre.hN
    obtain ⟨h2, f2⟩ := FamHome.atLerfWalkS rest s1 s' h1 hw' (pre.tail w1)
      (fun y hy => f1.noFam (hl y hy) (pre.lreg y hy).2)
      (fun e' he' hp' => by
        have hp0 : HoonMap.get s.sofp e'.o = none := by rw [← hsp e' he']; exact hp'
        obtain ⟨b1, b2⟩ := hB e' (List.mem_cons_of_mem _ he') hp0
        refine ⟨fun o' c hc => b1 o' c (by rw [← w1.soft]; exact hc), fun y hy => ?_⟩
        exact f1.noFam (b2 y hy) (hlt e' he' y hy))
      (fun e' he' sp' hp' y hy => by
        have hp0 : HoonMap.get s.sofp e'.o = some sp' := by rw [← hsp e' he']; exact hp'
        obtain ⟨c, hc, hf⟩ := hS e' (List.mem_cons_of_mem _ he') sp' hp0 y hy
        exact f1.grow sp'.o c y hc hf)
    exact ⟨h2, f1.trans f2 w1.step.re_le⟩

end Formalization.SkaModel.RunSpec
