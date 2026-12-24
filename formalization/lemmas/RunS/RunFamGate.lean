import lemmas.RunS.RunFamLeaf

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]
variable {blQ : Type} {blT : Formalization.SkaModel.Frame → blQ} {blO : Formalization.SkaModel.Frame → Formalization.SkaModel.Frame} {blG : Formalization.SkaModel.Trace → Prop} [Formalization.SkaModel.RunSpec.BlurAt blT blO blG]

/-!
# The pass of (HOME): the gates at a soft label (track RN1, Fable 5.2, run 36)

The gates of a soft entry do two things that `FamHome.frame` does not cover (`RunFamLeaf.lean`):

* `+soft-ask` (Hoon line 5397, `softAsk`) RECORDS A REQUEST at the call that the label names.  The registers of
  its need are in the family of that call already (they are the registers of the entry, (PEND-FAM)), so no
  family grows by an old register; what the request reads must be in no family.  `FamHome.record`.
* the gate of `+lerf` at a soft label (`lerfGateS`) puts moves IN FRONT OF THE BLOCK OF THE BOND: ops whose
  registers are in the family of that call or in no family, whose destinations are in the family already.
  `FamHome.bond`.

Both rest on `Fam.apart`: the families of two open calls are apart, by (FAM-HOME) and (OWN-APART) of `StOK`.
-/

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.Raw.SectCountCheck
open Formalization.Compiler (TreapMap)
open Lazy

/-- A home block of a call is one of its labels. -/
theorem HomeB.ownLab {o : Nat} {c : SoftCall} {y : Nat} (h : HomeB o c y) : OwnLab o c y := by
  rcases h with e | e | e | e
  · exact Or.inr (Or.inl e)
  · exact Or.inr (Or.inr (Or.inr (Or.inl e)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr e)))
  · exact Or.inr (Or.inr (Or.inl e))

/-- The block of the bond of an open call is a home block of no other open call ((OWN-APART)). -/
theorem HomeB.apart {s : GenSf TM} (hok : StOK s) {o o' : Nat} {c c' : SoftCall}
    (hc : HoonMap.get s.soft o = some c) (hc' : HoonMap.get s.soft o' = some c') (hne : o ≠ o') :
    ¬ HomeB o c o' :=
  fun hh => hok.dom.apart o c o' c' hc hc' hne o' hh.ownLab (Or.inr (Or.inl rfl))

/-- **The families of two open calls are apart.** -/
theorem Fam.apart {s : GenSf TM} (h : FamHome s) (hok : StOK s) {o o' : Nat} {c c' : SoftCall}
    (hc : HoonMap.get s.soft o = some c) (hc' : HoonMap.get s.soft o' = some c') (hne : o ≠ o') {x : Nat}
    (hf : Fam s o c x) (hf' : Fam s o' c' x) : False := by
  have H := h o c hc x hf
  rcases hf' with h1 | ⟨q, hq, h1⟩ | ⟨b, hb, h1⟩
  · exact H.ned o' c' hc' (Ne.symm hne) h1
  · exact H.oth o' c' hc' (Ne.symm hne) q hq h1
  · obtain ⟨p, hp, hx⟩ := List.mem_flatMap.1 h1
    exact H.blk o' b hb (HomeB.apart hok hc hc' hne)
      (List.mem_append_left _ (List.mem_flatMap.2 ⟨p, hp, famOp_sub hx⟩))

/-- (OWN-APART) as a fact of the soft calls alone: the block of the bond of an open call is a home block of no
other open call.  It does not read the recorded requests, so it holds across records (thirty-eighth run). -/
def BondApart (s : GenSf TM) : Prop :=
  ∀ o c o' c', HoonMap.get s.soft o = some c → HoonMap.get s.soft o' = some c' → o ≠ o' → ¬ HomeB o c o'

theorem BondApart.of_ok {s : GenSf TM} (hok : StOK s) : BondApart s :=
  fun _ _ _ _ hc hc' hne => HomeB.apart hok hc hc' hne

/-- `Fam.apart` from (OWN-APART) alone. -/
theorem Fam.apartW {s : GenSf TM} (h : FamHome s) (hap : BondApart s) {o o' : Nat} {c c' : SoftCall}
    (hc : HoonMap.get s.soft o = some c) (hc' : HoonMap.get s.soft o' = some c') (hne : o ≠ o') {x : Nat}
    (hf : Fam s o c x) (hf' : Fam s o' c' x) : False := by
  have H := h o c hc x hf
  rcases hf' with h1 | ⟨q, hq, h1⟩ | ⟨b, hb, h1⟩
  · exact H.ned o' c' hc' (Ne.symm hne) h1
  · exact H.oth o' c' hc' (Ne.symm hne) q hq h1
  · obtain ⟨p, hp, hx⟩ := List.mem_flatMap.1 h1
    exact H.blk o' b hb (hap o c o' c' hc hc' hne)
      (List.mem_append_left _ (List.mem_flatMap.2 ⟨p, hp, famOp_sub hx⟩))

/-- **(FAM-HOME) across a recorded request** (`+soft-ask`): the call at `po` gets the request `q`, whose need
is of registers of the family of that call and whose source, as the open code reads it, is in no family. -/
theorem FamHome.record {sa sb : GenSf TM} (h : FamHome sa) (hok : StOK sa) (hg : sb.g = sa.g) {po : Nat}
    {c : SoftCall} {q : Nat × Need × Nat × Nat} (hc : HoonMap.get sa.soft po = some c)
    (hpo : HoonMap.get sb.soft po = some { c with req := q :: c.req })
    (hoth : ∀ o, o ≠ po → HoonMap.get sb.soft o = HoonMap.get sa.soft o)
    (hsrc : NoFam sa (unproxy sa.g.cond q.1)) (hned : ∀ x ∈ flattenNeed q.2.1, Fam sa po c x) :
    FamHome sb ∧ FamFr sa sb ∧ FamKeep sa sb := by
  -- every call behind the step is a call before it with the same fields, its requests with `q` at `po`
  have key : ∀ o e', HoonMap.get sb.soft o = some e' → ∃ e, HoonMap.get sa.soft o = some e ∧
      e'.ned = e.ned ∧ e'.kin = e.kin ∧ e'.pro = e.pro ∧ e'.aux = e.aux ∧ (e'.plain = e.plain ∧ e'.last = e.last) ∧
      (∀ q' ∈ e'.req, q' ∈ e.req ∨ (o = po ∧ e = c ∧ q' = q)) ∧ (∀ q' ∈ e.req, q' ∈ e'.req) := by
    intro o e' he'
    by_cases ho : o = po
    · rw [ho, hpo] at he'
      cases he'
      exact ⟨c, by rw [ho]; exact hc, rfl, rfl, rfl, rfl, ⟨rfl, rfl⟩,
        fun q' hq' => (List.mem_cons.1 hq').elim (fun e => Or.inr ⟨ho, rfl, e⟩) Or.inl,
        fun q' hq' => List.mem_cons_of_mem _ hq'⟩
    · rw [hoth o ho] at he'
      exact ⟨e', he', rfl, rfl, rfl, rfl, ⟨rfl, rfl⟩, fun q' hq' => Or.inl hq', fun q' hq' => hq'⟩
  have key2 : ∀ o e, HoonMap.get sa.soft o = some e → ∃ e', HoonMap.get sb.soft o = some e' := by
    intro o e he
    by_cases ho : o = po
    · exact ⟨_, by rw [ho]; exact hpo⟩
    · exact ⟨e, by rw [hoth o ho]; exact he⟩
  have famB : ∀ o e' e x, HoonMap.get sa.soft o = some e → e'.ned = e.ned →
      (∀ q' ∈ e'.req, q' ∈ e.req ∨ (o = po ∧ e = c ∧ q' = q)) → Fam sb o e' x → Fam sa o e x := by
    intro o e' e x he hn hr hf
    rcases hf with h1 | ⟨q', hq', h1⟩ | ⟨b, hb, h1⟩
    · exact Or.inl (by rw [← hn]; exact h1)
    · rcases hr q' hq' with h2 | ⟨h2, h3, h4⟩
      · exact Or.inr (Or.inl ⟨q', h2, h1⟩)
      · rw [h4] at h1; rw [h2, h3]; exact hned x h1
    · exact Or.inr (Or.inr ⟨b, by rw [← hg]; exact hb, h1⟩)
  have famF : ∀ o e' e x, e'.ned = e.ned → (∀ q' ∈ e.req, q' ∈ e'.req) → Fam sa o e x → Fam sb o e' x := by
    intro o e' e x hn hr hf
    rcases hf with h1 | ⟨q', hq', h1⟩ | ⟨b, hb, h1⟩
    · exact Or.inl (by rw [hn]; exact h1)
    · exact Or.inr (Or.inl ⟨q', hr q' hq', h1⟩)
    · exact Or.inr (Or.inr ⟨b, by rw [hg]; exact hb, h1⟩)
  have keep : FamKeep sa sb := fun o e' x he' hf => by
    obtain ⟨e, he, hn, _, _, _, _, hr, _⟩ := key o e' he'
    exact ⟨e, he, famB o e' e x he hn hr hf⟩
  refine ⟨fun o e' he' x hf => ?_, ⟨fun o e' x he' hf _ => keep o e' x he' hf, fun o e x he hf => ?_⟩, keep⟩
  · obtain ⟨e, he, hn, hk, hp, ha, hpl, hr, hr2⟩ := key o e' he'
    have hf0 := famB o e' e x he hn hr hf
    have H := h o e he x hf0
    have nf : ¬ NoFam sa x := fun n => n o e he hf0
    have hhome : ∀ y, HomeB o e' y → HomeB o e y := fun y hy => by
      unfold HomeB at hy ⊢
      rw [hpl.1, hpl.2, hk, ha] at hy
      exact hy
    refine ⟨fun y b hb hnh hx => H.blk y b (by rw [← hg]; exact hb) (fun hh => hnh (by
        unfold HomeB at hh ⊢
        rw [hpl.1, hpl.2, hk, ha]
        exact hh)) hx,
      fun ep body b hk2 ha2 hb hx => H.epi ep body b (by rw [← hk]; exact hk2) (by rw [← ha]; exact ha2)
        (by rw [← hg]; exact hb) hx,
      fun y e2' he2' q' hq' => ?_, fun y e2' he2' hne => ?_, fun y e2' he2' hk2 => ?_,
      by rw [hg]; exact H.nprox, fun k d hk2 => H.ndef k d (by rw [← hg]; exact hk2),
      fun y e2' he2' hne q' hq' => ?_, fun y b hb => H.par y b (by rw [← hg]; exact hb)⟩
    · obtain ⟨e2, he2, _, _, _, _, _, hr', _⟩ := key y e2' he2'
      rw [hg]
      rcases hr' q' hq' with h2 | ⟨_, _, h4⟩
      · exact H.src y e2 he2 q' h2
      · rw [h4]; exact fun e0 => nf (e0 ▸ hsrc)
    · obtain ⟨e2, he2, hn2, _⟩ := key y e2' he2'
      rw [hn2]; exact H.ned y e2 he2 hne
    · obtain ⟨e2, he2, _, hk', hp', _⟩ := key y e2' he2'
      rw [hp']; exact H.pro y e2 he2 (by rw [← hk']; exact hk2)
    · obtain ⟨e2, he2, _, _, _, _, _, hr', _⟩ := key y e2' he2'
      rcases hr' q' hq' with h2 | ⟨h2, h3, h4⟩
      · exact H.oth y e2 he2 hne q' h2
      · rw [h4]
        intro hx
        exact Fam.apart h hok he hc (fun e0 => hne (by rw [h2, e0])) hf0 (hned x hx)
  · obtain ⟨e', he'⟩ := key2 o e he
    obtain ⟨e0, he0, hn, _, _, _, _, _, hr2⟩ := key o e' he'
    rw [he] at he0
    cases he0
    exact ⟨e', he', famF o e' e x hn hr2 hf⟩

/-- **(FAM-HOME) across ops put in front of the block of a bond** (the gate of `+lerf` at a soft label): the
ops, as the open code reads them, name registers of the family of that call or of no family; what they bring
into the family (`famOp`) is in it already, or is NEW: at or above `re-gen` of the state before, no proxy and what
no proxy stands for (a look into a `%none` leaf of the entry's need gives a register and no op,
`lookPath`, and the moves of the meet write it); a new proxy and what it stands for are in no family.  Behind the
step a register of a family was in that family before, or is one of the new ones. -/
theorem FamHome.bond {sa sb : GenSf TM} (h : FamHome sa) (hok : StOK sa) (hso : sb.soft = sa.soft)
    {po : Nat} {c : SoftCall} (hc : HoonMap.get sa.soft po = some c) {K : List Pole}
    (hoth : ∀ y, y ≠ po → HoonMap.get (unpM sb.g) y = HoonMap.get (unpM sa.g) y)
    (hpo : HoonMap.get (unpM sb.g) po =
      (HoonMap.get (unpM sa.g) po).map fun b => ⟨b.par, K ++ b.body, b.fin⟩)
    (hK : ∀ p ∈ K, ∀ x ∈ Opt.poleRegs p, NoFam sa x ∨ Fam sa po c x)
    (hKf : ∀ p ∈ K, ∀ x ∈ famOp p, Fam sa po c x ∨
      (sa.g.re ≤ x ∧ HoonMap.get sb.g.cond x = none ∧ ∀ k d, HoonMap.get sb.g.cond k = some d → d.1 ≠ x))
    (hcond : ∀ k e, HoonMap.get sb.g.cond k = some e →
      HoonMap.get sa.g.cond k = some e ∨ (NoFam sa k ∧ NoFam sa e.1))
    (hun : ∀ r, r < sa.g.re → unproxy sb.g.cond r = unproxy sa.g.cond r) :
    FamHome sb ∧ FamFr sa sb ∧
      ∀ o c' x, HoonMap.get sb.soft o = some c' → Fam sb o c' x →
        (∃ c0, HoonMap.get sa.soft o = some c0 ∧ Fam sa o c0 x) ∨
          (o = po ∧ sa.g.re ≤ x ∧ ∃ p ∈ K, x ∈ famOp p) := by
  have old : ∀ b', HoonMap.get (unpM sb.g) po = some b' →
      ∃ b, HoonMap.get (unpM sa.g) po = some b ∧ b' = ⟨b.par, K ++ b.body, b.fin⟩ := by
    intro b' hb'
    rw [hpo] at hb'
    cases hb : HoonMap.get (unpM sa.g) po with
    | none => rw [hb] at hb'; cases hb'
    | some b => rw [hb] at hb'; exact ⟨b, rfl, (Option.some.inj hb').symm⟩
  have famB : ∀ o e x, HoonMap.get sa.soft o = some e → Fam sb o e x → Fam sa o e x ∨
      (o = po ∧ sa.g.re ≤ x ∧ HoonMap.get sb.g.cond x = none ∧
        (∀ k d, HoonMap.get sb.g.cond k = some d → d.1 ≠ x) ∧ ∃ p ∈ K, x ∈ famOp p) := by
    intro o e x he hf
    rcases hf with h1 | h1 | ⟨b', hb', h1⟩
    · exact Or.inl (Or.inl h1)
    · exact Or.inl (Or.inr (Or.inl h1))
    · by_cases ho : o = po
      · rw [ho] at hb' he ⊢
        rw [hc] at he
        cases he
        obtain ⟨b, hb, rfl⟩ := old b' hb'
        have h1' : x ∈ (K ++ b.body).flatMap famOp := h1
        rw [List.flatMap_append] at h1'
        rcases List.mem_append.1 h1' with h2 | h2
        · obtain ⟨p, hp, hx⟩ := List.mem_flatMap.1 h2
          rcases hKf p hp x hx with h3 | h3
          · exact Or.inl h3
          · exact Or.inr ⟨rfl, h3.1, h3.2.1, h3.2.2, p, hp, hx⟩
        · exact Or.inl (Or.inr (Or.inr ⟨b, hb, h2⟩))
      · rw [hoth o ho] at hb'
        exact Or.inl (Or.inr (Or.inr ⟨b', hb', h1⟩))
  have famF : ∀ o e x, Fam sa o e x → Fam sb o e x := by
    intro o e x hf
    rcases hf with h1 | h1 | ⟨b, hb, h1⟩
    · exact Or.inl h1
    · exact Or.inr (Or.inl h1)
    · by_cases ho : o = po
      · rw [ho] at hb ⊢
        refine Or.inr (Or.inr ⟨⟨b.par, K ++ b.body, b.fin⟩, by rw [hpo, hb]; rfl, ?_⟩)
        show x ∈ (K ++ b.body).flatMap famOp
        rw [List.flatMap_append]
        exact List.mem_append_right _ h1
      · exact Or.inr (Or.inr ⟨b, by rw [hoth o ho]; exact hb, h1⟩)
  have keep : ∀ o c' x, HoonMap.get sb.soft o = some c' → Fam sb o c' x →
      (∃ c0, HoonMap.get sa.soft o = some c0 ∧ Fam sa o c0 x) ∨
        (o = po ∧ sa.g.re ≤ x ∧ ∃ p ∈ K, x ∈ famOp p) := fun o e x he hf => by
    rw [hso] at he
    rcases famB o e x he hf with h1 | ⟨h1, h2, _, _, h3⟩
    · exact Or.inl ⟨e, he, h1⟩
    · exact Or.inr ⟨h1, h2, h3⟩
  have epne : ∀ ep body, c.kin = 2 → c.aux = some (ep, body) → ep ≠ po := fun ep body hk ha hy => by
    rw [hy] at ha
    obtain ⟨ep', body', ha', hlt⟩ := (hok.dom.shape po c hc).aux2 hk
    rw [ha] at ha'
    cases ha'
    have := (hok.dom.shape po c hc).pos.1
    omega
  refine ⟨fun o e he x hf => ?_, ⟨fun o e x he hf hlt => ?_, fun o e x he hf => ?_⟩, keep⟩
  · rw [hso] at he
    rcases famB o e x he hf with hf0 | ⟨ho, hre, hnp, hnd, _⟩
    · have H := h o e he x hf0
      have nf : ¬ NoFam sa x := fun n => n o e he hf0
      refine ⟨fun y b' hb' hhome hx => ?_, fun ep body b' hk ha hb' hx => ?_, fun y e' he' q hq => ?_,
        fun y e' he' hne => ?_, fun y e' he' hk => ?_, ?_, fun k d hk => ?_, fun y e' he' hne => ?_,
        fun y b' hb' hxp => ?_⟩
      · by_cases hy : y = po
        · rw [hy] at hb' hhome
          obtain ⟨b, hb, rfl⟩ := old b' hb'
          have hx' : x ∈ (K ++ b.body).flatMap Opt.poleRegs ++ Opt.finRegs b.fin := hx
          rw [List.flatMap_append, List.append_assoc] at hx'
          rcases List.mem_append.1 hx' with h2 | h2
          · obtain ⟨p, hp, hxp⟩ := List.mem_flatMap.1 h2
            rcases hK p hp x hxp with h3 | h3
            · exact nf h3
            · by_cases ho : o = po
              · exact hhome (Or.inl ho.symm)
              · exact Fam.apart h hok he hc ho hf0 h3
          · exact H.blk po b hb hhome h2
        · rw [hoth y hy] at hb'
          exact H.blk y b' hb' hhome hx
      · by_cases hy : ep = po
        · -- the epilogue of a deferred `%mean` is the block of no bond: below `plain` of its own call
          -- ((K2-AUX), (POS)), and no home block of another call ((OWN-APART))
          exfalso
          rw [hy] at ha
          by_cases ho : o = po
          · rw [ho] at he
            rw [hc] at he
            cases he
            obtain ⟨ep', body', ha', hlt⟩ := (hok.dom.shape po c hc).aux2 hk
            rw [ha] at ha'
            cases ha'
            have := (hok.dom.shape po c hc).pos.1
            omega
          · exact HomeB.apart hok he hc ho (Or.inr (Or.inr (Or.inl ⟨hk, body, ha⟩)))
        · rw [hoth ep hy] at hb'
          exact H.epi ep body b' hk ha hb' hx
      · rw [hso] at he'
        rw [hun q.1 (hok.soft.req y e' he' q hq).1]
        exact H.src y e' he' q hq
      · rw [hso] at he'; exact H.ned y e' he' hne
      · rw [hso] at he'; exact H.pro y e' he' hk
      · cases hk : HoonMap.get sb.g.cond x with
        | none => rfl
        | some d =>
          rcases hcond x d hk with h1 | ⟨h1, _⟩
          · rw [H.nprox] at h1; cases h1
          · exact absurd h1 nf
      · rcases hcond k d hk with h1 | ⟨_, h2⟩
        · exact H.ndef k d h1
        · exact fun e0 => nf (e0 ▸ h2)
      · rw [hso] at he'; exact H.oth y e' he' hne
      · by_cases hy : y = po
        · rw [hy] at hb'
          obtain ⟨b, hb, rfl⟩ := old b' hb'
          exact H.par po b hb hxp
        · rw [hoth y hy] at hb'
          exact H.par y b' hb' hxp
    · -- a new register that the ops bring into the family: nothing of the state before names it
      rw [ho] at he ⊢
      rw [hc] at he
      cases he
      have old' : ∀ y b', y ≠ po → HoonMap.get (unpM sb.g) y = some b' → RegsBelow sa.g.re b' :=
        fun y b' hy hb' => unpM_regs hok (by rw [← hoth y hy]; exact hb')
      refine ⟨fun y b' hb' hhome hx => ?_, fun ep body b' hk ha hb' hx => ?_, fun y e' he' q hq => ?_,
        fun y e' he' hne => ?_, fun y e' he' hk => ?_, hnp, hnd, fun y e' he' hne => ?_,
        fun y b' hb' hxp => ?_⟩
      · have R := old' y b' (fun hy => hhome (Or.inl hy)) hb'
        rcases List.mem_append.1 hx with h2 | h2
        · obtain ⟨p, hp, hxp⟩ := List.mem_flatMap.1 h2
          have := R.body p hp x hxp; omega
        · have := R.fin x h2; omega
      · have R := old' ep b' (epne ep body hk ha) hb'
        rcases List.mem_append.1 hx with h2 | h2
        · obtain ⟨p, hp, hxp⟩ := List.mem_flatMap.1 h2
          have := R.body p (List.dropLast_subset _ hp) x hxp; omega
        · have := R.fin x h2; omega
      · rw [hso] at he'
        have hq1 := (hok.soft.req y e' he' q hq).1
        rw [hun q.1 hq1]
        have := unproxy_lt hok hq1
        omega
      · rw [hso] at he'
        intro hx
        have := (hok.soft.regs y e' he').1 x hx; omega
      · rw [hso] at he'
        have := (hok.soft.regs y e' he').2 hk; omega
      · rw [hso] at he'
        intro q hq hx
        have := (hok.soft.req y e' he' q hq).2 x hx; omega
      · by_cases hy : y = po
        · rw [hy] at hb'
          obtain ⟨b, hb, rfl⟩ := old b' hb'
          have := (unpM_regs hok hb).par x hxp; omega
        · have := (old' y b' hy hb').par x hxp; omega
  · rcases keep o e x he hf with h1 | ⟨_, h2, _⟩
    · exact h1
    · omega
  · exact ⟨e, by rw [hso]; exact he, famF o e x hf⟩

/-! ## A recorded request whose need holds registers that occur nowhere (thirty-eighth run)

The gate of `+kern` and of `+collapse-lazy-atom` at a soft label records the need that `+sure-require-look`
hands back with no op (`lop = ~`): a look into a `%none` leaf gives a NEW register and no op (the finding of the
thirty-seventh run at the gate of `+lerf`), so the recorded need may hold registers that the entry's need does
not hold.  `FamHome.record` asks that the recorded need is of registers of the family already; `FamHome.recordN`
lets them also be registers that occur nowhere in the state (`Unused`), which join the family of that call. -/

/-! `Unused` (the register occurs nowhere in the state) is in `RunFamDef.lean`, with the leaves that read it. -/

/-- A register at or above `re-gen` occurs nowhere. -/
theorem Unused.of_ge {s : GenSf TM} (hok : StOK s) {x : Nat} (hx : s.g.re ≤ x) : Unused s x := by
  have hcn : HoonMap.get s.g.cond x = none := by
    cases e : HoonMap.get s.g.cond x with
    | none => rfl
    | some v => have := (hok.cond x v e).1; omega
  refine ⟨fun y b hb hm => ?_, hcn, fun k e hk he => ?_, fun y e' he' => ⟨fun hm => ?_,
    fun hk he => ?_, fun q hq => ⟨fun he => ?_, fun hm => ?_⟩⟩, fun y b hb hm => ?_⟩
  · obtain ⟨_, h2, h3⟩ := unpM_regs hok hb
    rcases List.mem_append.1 hm with hm | hm
    · obtain ⟨p, hp, hxp⟩ := List.mem_flatMap.1 hm
      have := h2 p hp x hxp; omega
    · have := h3 x hm; omega
  · have := (hok.cond k e hk).2; omega
  · have := (hok.soft.regs y e' he').1 x hm; omega
  · have := (hok.soft.regs y e' he').2 hk; omega
  · have := unproxy_lt hok (hok.soft.req y e' he' q hq).1; omega
  · have := (hok.soft.req y e' he' q hq).2 x hm; omega
  · have := (unpM_regs hok hb).par x hm; omega

/-- A register that occurs nowhere is in no family. -/
theorem Unused.noFam {s : GenSf TM} {x : Nat} (h : Unused s x) : NoFam s x := fun o c hc hf => by
  rcases hf with h1 | ⟨q, hq, h1⟩ | ⟨b, hb, h1⟩
  · exact (h.call o c hc).1 h1
  · exact ((h.call o c hc).2.2 q hq).2 h1
  · obtain ⟨p, hp, hx⟩ := List.mem_flatMap.1 h1
    exact h.blk o b hb (List.mem_append_left _ (List.mem_flatMap.2 ⟨p, hp, famOp_sub hx⟩))

/-- A register that occurs nowhere occurs nowhere in the state with `re-gen` set to another value. -/
theorem Unused.reSet {s : GenSf TM} {N x : Nat} :
    Unused s x ↔ Unused (⟨{ s.g with re := N }, s.soft, s.sofp⟩ : GenSf TM) x :=
  ⟨fun h => ⟨fun y b hb => h.blk y b hb, h.nprox, fun k e hk => h.ndef k e hk, fun y e' he' => h.call y e' he',
      fun y b hb => h.par y b hb⟩,
    fun h => ⟨fun y b hb => h.blk y b hb, h.nprox, fun k e hk => h.ndef k e hk, fun y e' he' => h.call y e' he',
      fun y b hb => h.par y b hb⟩⟩

/-- **A register that occurs nowhere, across `+emit` of a block that does not name it** as the open code reads
the block, from a state with the same open code, calls and proxies. -/
theorem Unused.emitOf {sa s : GenSf TM} {x : Nat} (hu : Unused sa x) (hso : s.soft = sa.soft)
    (hU : ∀ y, HoonMap.get (unpM s.g) y = HoonMap.get (unpM sa.g) y) (hcond : s.g.cond = sa.g.cond) (b : Blob)
    (hb : ∀ y ∈ b.body.flatMap Opt.poleRegs ++ Opt.finRegs b.fin, unproxy sa.g.cond y ≠ x)
    (hbp : ∀ y ∈ b.par, unproxy sa.g.cond y ≠ x := by intro y hy; first | cases hy | simp at hy) :
    Unused (emitS s b) x := by
  have hc : (emitS s b).g.cond = sa.g.cond := hcond
  refine ⟨fun y b' hb' hm => ?_, by rw [hc]; exact hu.nprox, fun k e hk => hu.ndef k e (by rw [← hc]; exact hk),
    fun y e' he' => ?_, fun y b' hb' hm => ?_⟩
  · rw [get_unpM_emitS] at hb'
    split at hb'
    · cases hb'
      have hx' : ∃ y ∈ b.body.flatMap Opt.poleRegs ++ Opt.finRegs b.fin, x = unproxy s.g.cond y := by
        rcases List.mem_append.1 hm with hx | hx
        · obtain ⟨p, hp, hxp⟩ := List.mem_flatMap.1 hx
          obtain ⟨p0, hp0, rfl⟩ := List.mem_map.1 hp
          rw [poleRegs_renPole] at hxp
          obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hxp
          exact ⟨y, List.mem_append_left _ (List.mem_flatMap.2 ⟨p0, hp0, hy⟩), rfl⟩
        · have hx2 : x ∈ Opt.finRegs (renFin (unproxy s.g.cond) b.fin) := hx
          rw [finRegs_renFin] at hx2
          obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx2
          exact ⟨y, List.mem_append_right _ hy, rfl⟩
      obtain ⟨y, hy, e⟩ := hx'
      rw [hcond] at e
      exact hb y hy e.symm
    · rw [hU] at hb'; exact hu.blk y b' hb' hm
  · have he0 : HoonMap.get sa.soft y = some e' := by rw [← hso]; exact he'
    obtain ⟨a, b0, c0⟩ := hu.call y e' he0
    exact ⟨a, b0, fun q hq => ⟨by rw [hc]; exact (c0 q hq).1, (c0 q hq).2⟩⟩
  · rw [get_unpM_emitS] at hb'
    split at hb'
    · cases hb'
      obtain ⟨z, hz, e⟩ := List.mem_map.1 (show x ∈ b.par.map (unproxy s.g.cond) from hm)
      rw [hcond] at e
      exact hbp z hz e
    · rw [hU] at hb'; exact hu.par y b' hb' hm

/-- **(FAM-HOME) across a recorded request whose need may hold registers that occur nowhere**: the call at `po`
gets the request `q`; a register of its need is in the family of that call already or occurs nowhere in the
state; its source, as the open code reads it, is in no family and is none of those registers.  Behind the step
every family holds what it held, and a register of a family was in that family before or is one of the
registers of `q` that occurred nowhere, in the family of the call at `po`. -/
theorem FamHome.recordNW {sa sb : GenSf TM} (h : FamHome sa) (hap : BondApart sa) (hg : sb.g = sa.g) {po : Nat}
    {c : SoftCall} {q : Nat × Need × Nat × Nat} (hc : HoonMap.get sa.soft po = some c)
    (hpo : HoonMap.get sb.soft po = some { c with req := q :: c.req })
    (hoth : ∀ o, o ≠ po → HoonMap.get sb.soft o = HoonMap.get sa.soft o)
    (hsrc : NoFam sa (unproxy sa.g.cond q.1))
    (hsrcN : ∀ x ∈ flattenNeed q.2.1, Unused sa x → unproxy sa.g.cond q.1 ≠ x)
    (hned : ∀ x ∈ flattenNeed q.2.1, Fam sa po c x ∨ Unused sa x) :
    FamHome sb ∧
      (∀ o e x, HoonMap.get sa.soft o = some e → Fam sa o e x →
        ∃ e', HoonMap.get sb.soft o = some e' ∧ Fam sb o e' x) ∧
      ∀ o e' x, HoonMap.get sb.soft o = some e' → Fam sb o e' x →
        (∃ e, HoonMap.get sa.soft o = some e ∧ Fam sa o e x) ∨
          (o = po ∧ x ∈ flattenNeed q.2.1 ∧ Unused sa x) := by
  have key : ∀ o e', HoonMap.get sb.soft o = some e' → ∃ e, HoonMap.get sa.soft o = some e ∧
      e'.ned = e.ned ∧ e'.kin = e.kin ∧ e'.pro = e.pro ∧ e'.aux = e.aux ∧ (e'.plain = e.plain ∧ e'.last = e.last) ∧
      (∀ q' ∈ e'.req, q' ∈ e.req ∨ (o = po ∧ e = c ∧ q' = q)) ∧ (∀ q' ∈ e.req, q' ∈ e'.req) := by
    intro o e' he'
    by_cases ho : o = po
    · rw [ho, hpo] at he'
      cases he'
      exact ⟨c, by rw [ho]; exact hc, rfl, rfl, rfl, rfl, ⟨rfl, rfl⟩,
        fun q' hq' => (List.mem_cons.1 hq').elim (fun e => Or.inr ⟨ho, rfl, e⟩) Or.inl,
        fun q' hq' => List.mem_cons_of_mem _ hq'⟩
    · rw [hoth o ho] at he'
      exact ⟨e', he', rfl, rfl, rfl, rfl, ⟨rfl, rfl⟩, fun q' hq' => Or.inl hq', fun q' hq' => hq'⟩
  have key2 : ∀ o e, HoonMap.get sa.soft o = some e → ∃ e', HoonMap.get sb.soft o = some e' := by
    intro o e he
    by_cases ho : o = po
    · exact ⟨_, by rw [ho]; exact hpo⟩
    · exact ⟨e, by rw [hoth o ho]; exact he⟩
  have famB : ∀ o e' e x, HoonMap.get sa.soft o = some e → e'.ned = e.ned →
      (∀ q' ∈ e'.req, q' ∈ e.req ∨ (o = po ∧ e = c ∧ q' = q)) → Fam sb o e' x →
      Fam sa o e x ∨ (o = po ∧ x ∈ flattenNeed q.2.1 ∧ Unused sa x) := by
    intro o e' e x he hn hr hf
    rcases hf with h1 | ⟨q', hq', h1⟩ | ⟨b, hb, h1⟩
    · exact Or.inl (Or.inl (by rw [← hn]; exact h1))
    · rcases hr q' hq' with h2 | ⟨h2, h3, h4⟩
      · exact Or.inl (Or.inr (Or.inl ⟨q', h2, h1⟩))
      · rw [h4] at h1
        rcases hned x h1 with h5 | h5
        · rw [h2, h3]; exact Or.inl h5
        · exact Or.inr ⟨h2, h1, h5⟩
    · exact Or.inl (Or.inr (Or.inr ⟨b, by rw [← hg]; exact hb, h1⟩))
  have famF : ∀ o e' e x, e'.ned = e.ned → (∀ q' ∈ e.req, q' ∈ e'.req) → Fam sa o e x → Fam sb o e' x := by
    intro o e' e x hn hr hf
    rcases hf with h1 | ⟨q', hq', h1⟩ | ⟨b, hb, h1⟩
    · exact Or.inl (by rw [hn]; exact h1)
    · exact Or.inr (Or.inl ⟨q', hr q' hq', h1⟩)
    · exact Or.inr (Or.inr ⟨b, by rw [hg]; exact hb, h1⟩)
  refine ⟨fun o e' he' x hf => ?_, fun o e x he hf => ?_, fun o e' x he' hf => ?_⟩
  · obtain ⟨e, he, hn, hk, hp, ha, hpl, hr, hr2⟩ := key o e' he'
    rcases famB o e' e x he hn hr hf with hf0 | ⟨hpo', hxq, U⟩
    · have H := h o e he x hf0
      have nf : ¬ NoFam sa x := fun n => n o e he hf0
      refine ⟨fun y b hb hnh hx => H.blk y b (by rw [← hg]; exact hb) (fun hh => hnh (by
          unfold HomeB at hh ⊢
          rw [hpl.1, hpl.2, hk, ha]
          exact hh)) hx,
        fun ep body b hk2 ha2 hb hx => H.epi ep body b (by rw [← hk]; exact hk2) (by rw [← ha]; exact ha2)
          (by rw [← hg]; exact hb) hx,
        fun y e2' he2' q' hq' => ?_, fun y e2' he2' hne => ?_, fun y e2' he2' hk2 => ?_,
        by rw [hg]; exact H.nprox, fun k d hk2 => H.ndef k d (by rw [← hg]; exact hk2),
        fun y e2' he2' hne q' hq' => ?_, fun y b hb => H.par y b (by rw [← hg]; exact hb)⟩
      · obtain ⟨e2, he2, _, _, _, _, _, hr', _⟩ := key y e2' he2'
        rw [hg]
        rcases hr' q' hq' with h2 | ⟨_, _, h4⟩
        · exact H.src y e2 he2 q' h2
        · rw [h4]; exact fun e0 => nf (e0 ▸ hsrc)
      · obtain ⟨e2, he2, hn2, _⟩ := key y e2' he2'
        rw [hn2]; exact H.ned y e2 he2 hne
      · obtain ⟨e2, he2, _, hk', hp', _⟩ := key y e2' he2'
        rw [hp']; exact H.pro y e2 he2 (by rw [← hk']; exact hk2)
      · obtain ⟨e2, he2, _, _, _, _, _, hr', _⟩ := key y e2' he2'
        rcases hr' q' hq' with h2 | ⟨h2, h3, h4⟩
        · exact H.oth y e2 he2 hne q' h2
        · rw [h4]
          intro hx
          rcases hned x hx with h5 | h5
          · exact Fam.apartW h hap he hc (fun e0 => hne (by rw [h2, e0])) hf0 h5
          · exact nf h5.noFam
    · refine ⟨fun y b hb _ hx => U.blk y b (by rw [← hg]; exact hb) hx,
        fun ep body b _ _ hb hx => U.blk ep b (by rw [← hg]; exact hb) ?_,
        fun y e2' he2' q' hq' => ?_, fun y e2' he2' _ => ?_, fun y e2' he2' hk2 => ?_,
        by rw [hg]; exact U.nprox, fun k d hk2 => U.ndef k d (by rw [← hg]; exact hk2),
        fun y e2' he2' hne q' hq' => ?_, fun y b hb => U.par y b (by rw [← hg]; exact hb)⟩
      · rcases List.mem_append.1 hx with hx | hx
        · obtain ⟨p, hp', hxp⟩ := List.mem_flatMap.1 hx
          exact List.mem_append_left _ (List.mem_flatMap.2 ⟨p, List.dropLast_subset _ hp', hxp⟩)
        · exact List.mem_append_right _ hx
      · obtain ⟨e2, he2, _, _, _, _, _, hr', _⟩ := key y e2' he2'
        rw [hg]
        rcases hr' q' hq' with h2 | ⟨_, _, h4⟩
        · exact ((U.call y e2 he2).2.2 q' h2).1
        · rw [h4]; exact hsrcN x hxq U
      · obtain ⟨e2, he2, hn2, _⟩ := key y e2' he2'
        rw [hn2]; exact (U.call y e2 he2).1
      · obtain ⟨e2, he2, _, hk', hp', _⟩ := key y e2' he2'
        rw [hp']; exact (U.call y e2 he2).2.1 (by rw [← hk']; exact hk2)
      · obtain ⟨e2, he2, _, _, _, _, _, hr', _⟩ := key y e2' he2'
        rcases hr' q' hq' with h2 | ⟨h2, _, _⟩
        · exact ((U.call y e2 he2).2.2 q' h2).2
        · exact absurd (h2.trans hpo'.symm) hne
  · obtain ⟨e', he'⟩ := key2 o e he
    obtain ⟨e0, he0, hn, _, _, _, _, _, hr2⟩ := key o e' he'
    rw [he] at he0
    cases he0
    exact ⟨e', he', famF o e' e x hn hr2 hf⟩
  · obtain ⟨e, he, hn, _, _, _, _, hr, _⟩ := key o e' he'
    exact (famB o e' e x he hn hr hf).imp (fun h1 => ⟨e, he, h1⟩) id

/-- `FamHome.recordNW` from a well formed state. -/
theorem FamHome.recordN {sa sb : GenSf TM} (h : FamHome sa) (hok : StOK sa) (hg : sb.g = sa.g) {po : Nat}
    {c : SoftCall} {q : Nat × Need × Nat × Nat} (hc : HoonMap.get sa.soft po = some c)
    (hpo : HoonMap.get sb.soft po = some { c with req := q :: c.req })
    (hoth : ∀ o, o ≠ po → HoonMap.get sb.soft o = HoonMap.get sa.soft o)
    (hsrc : NoFam sa (unproxy sa.g.cond q.1))
    (hsrcN : ∀ x ∈ flattenNeed q.2.1, Unused sa x → unproxy sa.g.cond q.1 ≠ x)
    (hned : ∀ x ∈ flattenNeed q.2.1, Fam sa po c x ∨ Unused sa x) :
    FamHome sb ∧
      (∀ o e x, HoonMap.get sa.soft o = some e → Fam sa o e x →
        ∃ e', HoonMap.get sb.soft o = some e' ∧ Fam sb o e' x) ∧
      ∀ o e' x, HoonMap.get sb.soft o = some e' → Fam sb o e' x →
        (∃ e, HoonMap.get sa.soft o = some e ∧ Fam sa o e x) ∨
          (o = po ∧ x ∈ flattenNeed q.2.1 ∧ Unused sa x) :=
  h.recordNW (BondApart.of_ok hok) hg hc hpo hoth hsrc hsrcN hned

/-- (FAM-HOME) in a state with the same code and, label by label, the same soft calls. -/
theorem FamHome.softExt {sa sb : GenSf TM} (h : FamHome sa) (hg : sb.g = sa.g)
    (hs : ∀ o, HoonMap.get sb.soft o = HoonMap.get sa.soft o) : FamHome sb := by
  intro o c hc x hf
  have hc' : HoonMap.get sa.soft o = some c := by rw [← hs]; exact hc
  have hf' : Fam sa o c x := by
    unfold Fam at hf ⊢
    rw [← hg]; exact hf
  have H := h o c hc' x hf'
  exact ⟨fun y b hb => H.blk y b (by rw [← hg]; exact hb),
    fun ep body b hk ha hb => H.epi ep body b hk ha (by rw [← hg]; exact hb),
    fun y e' he' => by rw [hg]; exact H.src y e' (by rw [← hs]; exact he'),
    fun y e' he' => H.ned y e' (by rw [← hs]; exact he'),
    fun y e' he' => H.pro y e' (by rw [← hs]; exact he'),
    by rw [hg]; exact H.nprox, fun k d hk => H.ndef k d (by rw [← hg]; exact hk),
    fun y e' he' => H.oth y e' (by rw [← hs]; exact he'), fun y b hb => H.par y b (by rw [← hg]; exact hb)⟩

/-- **(FAM-HOME) across a list of recorded requests at one call** (the gate of `+mede` at a soft label: one
record for every atom where a cell is wanted): the source of each, as the open code reads it, is in no family
and is no register of the need of any of them; a register of the need of each is in the family of the call
already or occurs nowhere in the state.  Behind the step every family holds what it held, and a register of a
family was in that family before or is a register of the need of one of the records, in the family of the call
at `po`. -/
theorem FamHome.recordsN {sa : GenSf TM} {po : Nat} {c : SoftCall} (hc : HoonMap.get sa.soft po = some c) :
    ∀ (R : List (Nat × Need × Nat × Nat)) (sb : GenSf TM), FamHome sa → BondApart sa → sb.g = sa.g →
    HoonMap.get sb.soft po = some { c with req := R ++ c.req } →
    (∀ o, o ≠ po → HoonMap.get sb.soft o = HoonMap.get sa.soft o) →
    (∀ z ∈ R, NoFam sa (unproxy sa.g.cond z.1)) →
    (∀ z ∈ R, ∀ z' ∈ R, ∀ x ∈ flattenNeed z'.2.1, unproxy sa.g.cond z.1 ≠ x) →
    (∀ z ∈ R, ∀ x ∈ flattenNeed z.2.1, Fam sa po c x ∨ Unused sa x) →
    FamHome sb ∧
      (∀ o e x, HoonMap.get sa.soft o = some e → Fam sa o e x →
        ∃ e', HoonMap.get sb.soft o = some e' ∧ Fam sb o e' x) ∧
      ∀ o e' x, HoonMap.get sb.soft o = some e' → Fam sb o e' x →
        (∃ e, HoonMap.get sa.soft o = some e ∧ Fam sa o e x) ∨ (o = po ∧ ∃ z ∈ R, x ∈ flattenNeed z.2.1)
  | [], sb, h, _, hg, hpo, hoth, _, _, _ => by
    have hs : ∀ o, HoonMap.get sb.soft o = HoonMap.get sa.soft o := by
      intro o
      by_cases ho : o = po
      · rw [ho, hpo, hc]; rfl
      · exact hoth o ho
    have key : ∀ o e x, Fam sb o e x ↔ Fam sa o e x := fun o e x => by
      unfold Fam; rw [hg]
    exact ⟨h.softExt hg hs, fun o e x he hf => ⟨e, by rw [hs]; exact he, (key o e x).2 hf⟩,
      fun o e' x he' hf => Or.inl ⟨e', by rw [← hs]; exact he', (key o e' x).1 hf⟩⟩
  | z :: R', sb, h, hap, hg, hpo, hoth, hsrc, hsn, hned => by
    -- the state with the records of `R'`
    have hgetm : ∀ o, HoonMap.get (HoonMap.put sa.soft po { c with req := R' ++ c.req }) o =
        if o = po then some { c with req := R' ++ c.req } else HoonMap.get sa.soft o :=
      fun o => HoonMap.get_put _ _ _ _
    obtain ⟨hm, grm, kpm⟩ := FamHome.recordsN hc R'
      (⟨sa.g, HoonMap.put sa.soft po { c with req := R' ++ c.req }, sa.sofp⟩ : GenSf TM) h hap rfl
      (by show HoonMap.get (HoonMap.put sa.soft po _) po = _; rw [hgetm, if_pos rfl])
      (fun o ho => by show HoonMap.get (HoonMap.put sa.soft po _) o = _; rw [hgetm, if_neg ho])
      (fun z' hz' => hsrc z' (List.mem_cons_of_mem _ hz'))
      (fun z1 hz1 z2 hz2 => hsn z1 (List.mem_cons_of_mem _ hz1) z2 (List.mem_cons_of_mem _ hz2))
      (fun z' hz' => hned z' (List.mem_cons_of_mem _ hz'))
    have hcm : HoonMap.get (⟨sa.g, HoonMap.put sa.soft po { c with req := R' ++ c.req }, sa.sofp⟩ : GenSf TM).soft
        po = some { c with req := R' ++ c.req } := by
      show HoonMap.get (HoonMap.put sa.soft po _) po = _; rw [hgetm, if_pos rfl]
    have hzR : z ∈ z :: R' := List.mem_cons_self ..
    have hapm : BondApart (⟨sa.g, HoonMap.put sa.soft po { c with req := R' ++ c.req }, sa.sofp⟩ : GenSf TM) := by
      intro o e o' e' he he' hne hh
      have he1 : HoonMap.get (HoonMap.put sa.soft po { c with req := R' ++ c.req }) o = some e := he
      have he2 : HoonMap.get (HoonMap.put sa.soft po { c with req := R' ++ c.req }) o' = some e' := he'
      rw [hgetm] at he1 he2
      have hex : ∃ e0, HoonMap.get sa.soft o' = some e0 := by
        by_cases ho' : o' = po
        · exact ⟨c, by rw [ho']; exact hc⟩
        · rw [if_neg ho'] at he2; exact ⟨e', he2⟩
      obtain ⟨e0, he0⟩ := hex
      by_cases ho : o = po
      · rw [if_pos ho] at he1
        cases he1
        exact hap o c o' e0 (by rw [ho]; exact hc) he0 hne hh
      · rw [if_neg ho] at he1
        exact hap o e o' e0 he1 he0 hne hh
    obtain ⟨hb, grb, kpb⟩ := hm.recordNW (sb := sb) hapm hg (q := z) hcm hpo
      (fun o ho => by
        rw [hoth o ho]
        show _ = HoonMap.get (HoonMap.put sa.soft po _) o
        rw [hgetm, if_neg ho])
      (fun o e' he' hf => by
        rcases kpm o e' _ he' hf with ⟨e, he, hfe⟩ | ⟨_, z', hz', hx⟩
        · exact hsrc z hzR o e he hfe
        · exact hsn z hzR z' (List.mem_cons_of_mem _ hz') _ hx rfl)
      (fun x hx _ => hsn z hzR z hzR x hx)
      (fun x hx => by
        rcases hned z hzR x hx with hf | U
        · obtain ⟨e', he', hf'⟩ := grm po c x hc hf
          rw [hcm] at he'; cases he'
          exact Or.inl hf'
        · by_cases hex : ∃ z' ∈ R', x ∈ flattenNeed z'.2.1
          · obtain ⟨z', hz', hx'⟩ := hex
            exact Or.inl (Or.inr (Or.inl ⟨z', List.mem_append_left _ hz', hx'⟩))
          · refine Or.inr ⟨U.blk, U.nprox, U.ndef, fun y e' he' => ?_, U.par⟩
            have he1 : HoonMap.get (HoonMap.put sa.soft po { c with req := R' ++ c.req }) y = some e' := he'
            rw [hgetm] at he1
            by_cases hy : y = po
            · rw [if_pos hy] at he1
              cases he1
              obtain ⟨a, b, d⟩ := U.call po c hc
              refine ⟨a, b, fun q hq => ?_⟩
              rcases List.mem_append.1 hq with hq | hq
              · exact ⟨hsn q (List.mem_cons_of_mem _ hq) z hzR x hx, fun hxq => hex ⟨q, hq, hxq⟩⟩
              · exact d q hq
            · rw [if_neg hy] at he1
              exact U.call y e' he1)
    refine ⟨hb, fun o e x he hf => ?_, fun o e' x he' hf => ?_⟩
    · obtain ⟨e1, he1, hf1⟩ := grm o e x he hf
      exact grb o e1 x he1 hf1
    · rcases kpb o e' x he' hf with ⟨e1, he1, hf1⟩ | ⟨ho, hx, _⟩
      · rcases kpm o e1 x he1 hf1 with h1 | ⟨ho, z', hz', hx⟩
        · exact Or.inl h1
        · exact Or.inr ⟨ho, z', List.mem_cons_of_mem _ hz', hx⟩
      · exact Or.inr ⟨ho, z, hzR, hx⟩

end Formalization.SkaModel.RunSpec
