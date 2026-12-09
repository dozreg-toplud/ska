import lemmas.Ska.OptAliasFirst
import lemmas.Compiler.OptLinkTotalFinal

/-!
# `+alias` keeps `ReadsIn N` (track H, Gaps 13)

Track E's availability invariant (`TAv`, `TInvA` of `OptAliasAvail.lean`) at
**`UN bl N y := y ∈ allDefs bl ∨ y < N`**, which needs no path: the
immediates, the registers facts name and the `old` of every register done are
defined before or below `N`.  `Done` is cut to `UN` (`DoneS ∧ UN`): a
register done with no definition keeps its name, and a register read is in
`UN` by `ReadsIn N` (`bodyOK_restrict`, `bodyDone_restrict`).  The entry
facts `entryInfo nargs` name nothing.  Since track M40 `TInvA` takes the
availability predicate as a parameter: `alias_readsIn` reads `tav_at` and
`tav_pre` at `AvP ∧ UN` with `Done` cut to `UN` (the copies `TInvU`,
`tavU_start`, `tavU_pre`, `tavU_step`, `tavU_walk`, `tavU_at` went).

**`alias_readsIn`**: the body of `alias_defFirst`, with its `hr0` (the read
is defined before) replaced by the case split: a renamed read `old y` that
`tav_pre` gives as undefined before is below `N` by the `UN` half.
**`aliasReadsN`**: `AliasReadsN` (`OptLinkTotalFinal.lean`) for every `pick`
that picks a member, so **`gateTotalN`** and the final corollaries
**`optimize_total_finishLFX`** and **`optimize_total_finishLUX`** hold with no
hypothesis on the optimizer.  The decidable form of the invariant is checked
in `OptLinkTotalAvailCheck.lean`.
-/

namespace Formalization
namespace Compiler

open Nock SkaModel Opt

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

section
variable {Map : Type → Type} [HoonMap Map] [MapKeys Map]

/-- **The registers defined before or below `N`.** -/
def UN (bl : Map Blob) (N : Nat) (y : Nat) : Prop := y ∈ allDefs bl ∨ y < N

end

/-! ## `+alias` keeps `ReadsIn` -/

section
variable {Map : Type → Type} [HoonMap Map] [MapKeys Map] {pick : List Nat → Nat} {nargs : Nat} {bl : Map Blob}
  {topo : List Nat} {rev : Map (List Nat)} {gF : AGen Map}

/-- **`+alias` keeps `ReadsIn`**: the body of `alias_defFirst`, with the case
split on a renamed read that `tav_pre` gives as undefined before (at `UN`).  Since track O8
the input needs `ReadsIn` only on a set `K` holding every block the walk keeps
(`KeptBy`; the output has only those). -/
theorem alias_readsIn (hpick : ∀ l : List Nat, l ≠ [] → pick l ∈ l) (hD : DInvS bl Br) (hT : TopoInvR bl topo rev)
    {K : Nat → Prop} (hRd : ReadsInK nargs bl K) (hK : ∀ o, KeptBy pick nargs bl topo rev o → K o) (h : aliasWalk pick nargs bl topo (aliasInit rev) = some gF) :
    ReadsIn nargs gF.new := by
  have hS : AliasSSAB bl := hD.2.1
  have ht := hT.1.1
  have hGs := alias_targetsSub hT h
  intro o b' i r hro hb' hread
  obtain ⟨p, hπG⟩ := awi_reach_bpath hro
  obtain ⟨pre, l, g1, g2, b, st0, rb, rf, hto, h1, h2, h3, hne, hb, hA0, hrb, hrf, -, hbe⟩ :=
    aw_new ht hT.2 h hb'
  obtain ⟨info, imms, b1, edges, loc0, rb1, rf1, e1, e2, e3, e4, e5, e6, e7, -⟩ := awa_block_parts h2 hne
  rw [hb] at e3; cases e3
  have e0 := aStart_of_parts e1 e2 e4 e5
  rw [hA0] at e0; cases e0
  subst hbe
  have hI := sst_pre hpick hD hT hto h1
  -- `TInvA` at `AvP` and `UN` at once
  have hmono : ∀ p p' y, (∀ x ∈ p, x ∈ p') → AvP bl gF.new p y ∧ UN bl nargs y → AvP bl gF.new p' y ∧ UN bl nargs y :=
    fun _ _ _ hs hy => ⟨AvP.mono hs hy.1, hy.2⟩
  have hund : ∀ p y, y ∉ allDefs bl → UN bl nargs y → AvP bl gF.new p y ∧ UN bl nargs y := fun _ _ hy hu => ⟨Or.inl hy, hu⟩
  have hA := tav_at hpick hD hT hmono hund (fun q _ _ _ hb hy => ⟨Or.inr ⟨q, List.mem_cons_self, _, hb, hy⟩,
    Or.inl (alias_allDefs hT h (bdef_allDefs hb hy))⟩) (fun o b k x hR hk hb hr => hRd o b k x hR (hK o hk) hb hr) h hto h1
  have hKo : K o := hK o ⟨pre, l, g1, hto, h1, hne⟩
  have ht' : TopoOK bl (pre ++ o :: l) := hto ▸ ht
  have hopre : o ∉ pre := fun h' => (List.nodup_append.mp ht'.1).2.2 o h' o List.mem_cons_self rfl
  have hGq : ∀ q ∈ pre, HoonMap.get gF.new q = HoonMap.get g1.new q := by
    intro q hq
    have hql : q ∉ l := fun h' => (List.nodup_append.mp ht'.1).2.2 q hq q (List.mem_cons_of_mem _ h') rfl
    have hqo : q ≠ o := fun e => hopre (e ▸ hq)
    rw [((awk_walk l g2 gF h3).2 q hql).2.2, ((awk_block h2).2 q hqo).2.2]
  have hπ : BPath bl (o :: p) := bpath_sub hGs hπG
  have hRo : Reach bl o := ssk_bpath_reach hπ o List.mem_cons_self
  have hsrc : ∀ k x, ReadAt b k x → UN bl nargs x := fun k x => hRd o b k x hRo hKo hb
  have hdefb : ∀ x ∈ blockDefs ({ par := b.par, body := rb.1, fin := rf.1 } : Blob), x ∈ allDefs gF.new :=
    fun x hx => bdef_allDefs hb' hx
  have fin : ∀ outa : List Pole, rb.1.take i = outa →
      ((AvP bl gF.new p r ∧ UN bl nargs r) ∨ r ∈ b.par ∨ r ∈ outa.filterMap aliasDst) →
      r ∈ allDefs gF.new ∨ r < nargs := by
    intro outa he hav
    rcases hav with ⟨hav | ⟨o', -, b'', hb'', hd⟩, hu⟩ | hav | hav
    · exact Or.inr (Or.resolve_left hu hav)
    · exact Or.inl (bdef_allDefs hb'' hd)
    · exact Or.inl (hdefb r (List.mem_append_left _ hav))
    · rw [← he] at hav
      obtain ⟨op, hop, hd⟩ := List.mem_filterMap.mp hav
      exact Or.inl (hdefb r (List.mem_append_right _ (List.mem_filterMap.mpr ⟨op, List.mem_of_mem_take hop, hd⟩)))
  rcases hread with hread | ⟨hi, hrf'⟩
  · -- a read of an op after
    obtain ⟨op', hop', hrd⟩ : ∃ op', rb.1[i]? = some op' ∧ r ∈ aliasReads op' := by
      simp only at hread
      rw [List.head?_drop] at hread
      cases hx : rb.1[i]? with
      | none => rw [hx] at hread; simp at hread
      | some op' => rw [hx] at hread; exact ⟨op', rfl, by simpa using hread⟩
    obtain ⟨k, op, sta, outa, st1, hk, hba, hl, hop⟩ := abody_at b.body _ rb.1 rb.2 hrb i op' hop'
    have e := aop_rename hop
    subst e
    obtain ⟨y, hy, rfl⟩ := areads_rename sta.old op hrd
    have hm : ∀ k' r', k' < k → ¬ DeadFill bl r' o k' := by
      intro k' r' hk' hdf
      obtain ⟨b5, hb5, -, -, himm, -⟩ := hdf
      rw [hb] at hb5; cases hb5
      have hmem : (b.body.drop k')[k - k']? = some op := by
        rw [List.getElem?_drop, show k' + (k - k') = k by omega]; exact hk
      obtain ⟨n, d, rfl⟩ := himm op (List.mem_of_getElem? hmem)
      simp [aliasReads, aliasDst, poleRegs] at hy
    have hT0 := tav_pre hpick hD hGs hmono hund ht' hI hA hGq hb hπG e1 e2 e4 e5 hm hsrc hba
    have hyr : ReadAt b k y := Or.inl (by rw [List.head?_drop, hk]; exact hy)
    have hdone := bodyDone_restrict _ _ (fun d => DoneS bl pre p b d ∧ UN bl nargs d) y
      (awa_read_done hS hπ hb hopre hyr) (fun x hx hu => ⟨hx, hu⟩) (hsrc k y hyr)
    have hsplit := hrb
    rw [← List.take_append_drop k b.body, aliasBody_append, hba, Option.bind_some] at hsplit
    obtain ⟨⟨outb, st'⟩, -, es⟩ := Option.map_eq_some_iff.mp hsplit
    have htake : rb.1.take i = outa := by rw [← es, ← hl]; exact List.take_left
    exact fin outa htake (hT0.old y hdone)
  · -- a read of the end after
    simp only at hi hrf'
    by_cases hbom : ∃ u, b.fin = Termin.bom u
    · obtain ⟨u, hu⟩ := hbom
      rw [hu] at hrf
      simp only [aliasFin, Option.some.injEq] at hrf
      rw [← hrf] at hrf'
      simp [finRegs] at hrf'
    · have hm : ∀ k r', k < b.body.length → ¬ DeadFill bl r' o k := fun k r' _ hdf => by
        obtain ⟨b5, hb5, hu, -⟩ := hdf
        rw [hb] at hb5; cases hb5; exact hbom hu
      have hba : Opt.aliasBody pick (b.body.take b.body.length) ⟨g1.old, loc0, imms⟩ = some rb := by
        rw [List.take_length]; exact hrb
      have hT0 := tav_pre hpick hD hGs hmono hund ht' hI hA hGq hb hπG e1 e2 e4 e5 hm hsrc hba
      obtain ⟨y, hy, rfl⟩ := afin_regs hrf (hD.2.2 o b hb) r hrf'
      have hyr : ReadAt b b.body.length y := Or.inr ⟨rfl, hy⟩
      have hdone := bodyDone_restrict _ _ (fun d => DoneS bl pre p b d ∧ UN bl nargs d) y
        (awa_read_done hS hπ hb hopre hyr) (fun x hx hu => ⟨hx, hu⟩) (hsrc _ y hyr)
      exact fin rb.1 (by rw [hi]; exact List.take_length) (hT0.old y hdone)

end

/-! ## `AliasReadsN` and the totality of `+optimize` -/

section
variable {Map : Type → Type} [HoonMap Map] [MapKeys Map]

/-- **`AliasReadsN` holds** for every `pick` that picks a member, at `DInvR`
with any clause `Br` on the trace hints (`AliasReadsN` is the bracket). -/
theorem aliasReadsN {pick : List Nat → Nat} (hpick : ∀ l : List Nat, l ≠ [] → pick l ∈ l)
    {Br : Map Blob → Prop} : ∀ N (bl : Map Blob) topo rev f bl', DInvR bl Br → TopoInvR bl topo rev →
      ReadsIn N bl → aliasM pick N bl rev topo = some (f, bl') → ReadsIn N bl' := by
  intro N bl topo rev f bl' hJ hT hR h
  obtain ⟨gF, hw, he⟩ := Option.map_eq_some_iff.mp h
  simp only [Prod.mk.injEq] at he
  obtain ⟨-, rfl⟩ := he
  exact alias_readsIn hpick (dInvR_dInvS hJ) hT (hR.k _) (fun _ _ => trivial) hw

end

open Comp Raw Pill Hoon in
/-- **`GateTotalN`** (track D's `RawInvStX.lean`), with no hypothesis. -/
theorem gateTotalN : GateTotalN := gateTotalN_of (aliasReadsN fun l hl => Ana.pickR_mem l hl)

section
open Comp Raw Pill Hoon
variable {S : Type} [HoonSet S]

open Pill Hoon in
/-- **The pill's `+optimize` returns on the raw n-ary code of every nomm of
`FragX`**, with no hypothesis on the optimizer. -/
theorem optimize_total_finishLFX {nm : Nomm} (hf : FragX (S := S) nm) (hc : sixCount nm ≤ 255)
    {ord : NeedOrd} {less : Cape} {bake : Need → Need × List (Nat × Noun)} (hbake : ∀ ned, bake ned = (ned, []))
    {c' : Straight (TreapMap mugF)} (h : finishLF (S := S) (Map := TreapMap mugF) nm ord less bake = some c') :
    ∃ sfuel fuel s', Opt.optimizeF fuel ⟨Opt.aliasM (Ana.pickR FinMap), Opt.trimTraceHints,
      Opt.switchChains sfuel⟩ c' = some s' ∧ nock (C optBody (C c'.toNoun optC)) optBody = some s'.toNoun :=
  opt_total_finishLFX' (aliasReadsN fun l hl => Ana.pickR_mem l hl) hf hc hbake h

open Pill Hoon in
/-- **The same for the raw whole-subject code.** -/
theorem optimize_total_finishLUX {nm : Nomm} (hf : FragX (S := S) nm) (hc : sixCount nm ≤ 255)
    {c' : Straight (TreapMap mugF)} (h : finishLU (S := S) (Map := TreapMap mugF) nm = some c') :
    ∃ sfuel fuel s', Opt.optimizeF fuel ⟨Opt.aliasM (Ana.pickR FinMap), Opt.trimTraceHints,
      Opt.switchChains sfuel⟩ c' = some s' ∧ nock (C optBody (C c'.toNoun optC)) optBody = some s'.toNoun :=
  opt_total_finishLUX' (aliasReadsN fun l hl => Ana.pickR_mem l hl) hf hc h

end

end Compiler
end Formalization
